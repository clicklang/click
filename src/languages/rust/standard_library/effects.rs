//! Structural declarations of the bundled interfaces. Index the catalog
//! once, separately from specialization of a particular program. No project
//! file can supply these declarations or register an assumed operation.
use super::{LoanObserver, names};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::LazyLock;

type Name = &'static str;

#[derive(Clone, Copy, Debug)]
pub struct IndexedOwner {
    pub name: Name,
    pub module: Name,
    pub length: Name,
    pub element: Name,
    pub cleanup: Name,
}

impl IndexedOwner {
    pub fn instance(self, element: &str) -> String {
        names::indexed_path(&[self.name])
            .expect("registered indexed path")
            .instance(element)
    }
}

#[derive(Clone, Copy)]
pub(in crate::languages::rust) struct Handle {
    pub range: bool,
    pub mutable: bool,
    pub owner: Name,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Backing {
    Shared,
    Mutable,
    Inherited,
    Detached,
    DetachedMut,
}

#[derive(Clone, Copy)]
pub(super) struct Loan {
    pub backing: Backing,
    pub with_result: bool,
    /// The prefix of the opening's scalar arguments used at expiry.
    pub saved: usize,
}

mod signature;
use signature::Declaration;

/// The files are trusted library inputs. A malformed declaration is a
/// build defect, never grounds to infer a default contract.
#[derive(Default)]
pub(super) struct Catalog {
    declarations: BTreeMap<String, Declaration>,
    pub preconditions: BTreeMap<Name, (Name, Name)>,
    pub owners: BTreeMap<Name, IndexedOwner>,
    pub drops: BTreeMap<String, IndexedOwner>,
    pub layouts: BTreeMap<Name, u32>,
    pub handles: BTreeMap<Name, Handle>,
    pub observers: BTreeMap<Name, LoanObserver>,
    pub loans: BTreeMap<Name, Loan>,
    pub forwards: BTreeSet<Name>,
    pub receivers: BTreeMap<Name, Name>,
    pub conversions: BTreeSet<Name>,
    pub splits: BTreeMap<Name, Name>,
    pub nested: BTreeSet<Name>,
}

fn key(name: &str) -> String {
    names::qualified_name(name.split("::"))
}

pub(super) static CATALOG: LazyLock<Catalog> = LazyLock::new(|| {
    Catalog::read(
        &[
            super::CORE_LIBRARY,
            super::INDEX_LIBRARY,
            super::BORROWED_LIBRARY,
        ],
        include_str!("../../../../library/rust/effects.interface.click"),
    )
    .expect("invalid bundled Rust interface")
});

fn insert<K: Ord, V>(index: &mut BTreeMap<K, V>, key: K, value: V) -> bool {
    index.insert(key, value).is_none()
}

impl Catalog {
    pub(super) fn declaration(&self, generic: &str) -> Option<&Declaration> {
        crate::instrumentation::record_deterministic_work(1);
        self.declarations.get(generic)
    }

    fn read(files: &[Name], source: Name) -> Result<Self, String> {
        let mut out = Self::default();
        for &file in files {
            for line in file
                .lines()
                .filter_map(|s| s.trim_start().strip_prefix("fn "))
            {
                let (path, declaration) = Declaration::read(file, line)
                    .ok_or_else(|| format!("invalid generic head in {line}"))?;
                if !insert(&mut out.declarations, key(path), declaration) {
                    return Err(format!("duplicate library function {path}"));
                }
            }
        }
        let mut lines = source
            .lines()
            .map(|s| s.split_once("//").map_or(s, |(code, _)| code))
            .flat_map(str::split_whitespace);
        while let Some(kind) = lines.next() {
            let mut words = Vec::new();
            loop {
                let word = lines
                    .next()
                    .ok_or_else(|| format!("unterminated {kind} declaration"))?;
                if let Some(name) = word.strip_suffix(';') {
                    words.push(name);
                    break;
                }
                words.push(word);
            }
            let has = |path: &str| out.declarations.contains_key(&key(path));
            let valid = match (kind, words.as_slice()) {
                ("predicate", &[member, "in", path, "=", binding]) => {
                    let module = path
                        .strip_prefix('"')
                        .and_then(|s| s.strip_suffix('"'))
                        .ok_or_else(|| format!("missing library path for {member}"))?;
                    let operation = binding
                        .strip_prefix("requires(")
                        .and_then(|s| s.strip_suffix(')'))
                        .ok_or_else(|| format!("expected requires(operation) for {member}"))?;
                    operation.contains("::")
                        && member.contains("::")
                        && insert(&mut out.preconditions, operation, (module, member))
                }
                (
                    "indexed",
                    &[
                        name,
                        "in",
                        path,
                        "length",
                        length,
                        "element",
                        element,
                        "cleanup",
                        cleanup,
                    ],
                ) if has(cleanup)
                    && names::indexed_path(&[name]).is_some()
                    && cleanup.split_once("::").is_some_and(|(ty, _)| ty == name) =>
                {
                    let module = path
                        .strip_prefix('"')
                        .and_then(|path| path.strip_suffix('"'))
                        .ok_or_else(|| format!("missing library path for {name}"))?;
                    let namespace = module
                        .strip_prefix("library/")
                        .and_then(|path| path.strip_suffix(".click"))
                        .ok_or_else(|| format!("invalid library path for {name}"))?;
                    let prefix = format!("click::{}::", namespace.replace('/', "::"));
                    let projection = |path: &str| {
                        path.strip_prefix(&prefix).is_some_and(|function| {
                            !function.is_empty() && !function.contains("::")
                        })
                    };
                    if !projection(length) || !projection(element) || length == element {
                        return Err(format!("invalid projections for {name} in {module}"));
                    }
                    let drop = &out.declarations[&key(cleanup)];
                    if !drop.cleanup(name) {
                        return Err(format!("incompatible cleanup signature for {name}"));
                    }
                    let owner = IndexedOwner {
                        name,
                        module,
                        length,
                        element,
                        cleanup,
                    };
                    insert(&mut out.owners, name, owner)
                        && insert(&mut out.drops, key(cleanup), owner)
                }
                ("layout", &[owner, "global", words, "words"]) => {
                    let size = words
                        .parse::<u32>()
                        .map_err(|_| format!("invalid layout for {owner}"))?;
                    size > 0 && insert(&mut out.layouts, owner, size)
                }
                ("observer", &[method]) => {
                    let observer = out
                        .declarations
                        .get(&key(method))
                        .ok_or_else(|| format!("unknown observer {method}"))?;
                    let (owner, _) = method
                        .split_once("::")
                        .ok_or_else(|| format!("unqualified observer {method}"))?;
                    observer.observer(owner)
                        && insert(&mut out.observers, method, LoanObserver { method })
                }
                ("range" | "cursor", &[name, access @ ("shared" | "mutable"), owner]) => insert(
                    &mut out.handles,
                    name,
                    Handle {
                        range: kind == "range",
                        mutable: access == "mutable",
                        owner,
                    },
                ),
                ("forwards", &[name]) => has(name) && out.forwards.insert(name),
                ("loan", &[name, backing, result @ ("result" | "without_result")]) => {
                    let backing = match backing {
                        "shared" => Backing::Shared,
                        "mutable" => Backing::Mutable,
                        "inherited" => Backing::Inherited,
                        "detached" => Backing::Detached,
                        "detached_mut" => Backing::DetachedMut,
                        _ => return Err(format!("unknown loan backing {backing}")),
                    };
                    has(name)
                        && has(&format!("{name}::on_expiry"))
                        && insert(
                            &mut out.loans,
                            name,
                            Loan {
                                backing,
                                with_result: result == "result",
                                saved: 0,
                            },
                        )
                }
                ("receiver", &[name, "via", conversion]) => {
                    out.conversions.insert(conversion);
                    has(name) && has(conversion) && insert(&mut out.receivers, name, conversion)
                }
                ("split", &[name, "via", child]) => {
                    has(&format!("{name}::end_half"))
                        && has(&format!("{child}::end_half"))
                        && insert(&mut out.splits, name, child)
                        && out.nested.insert(child)
                }
                _ => false,
            };
            if !valid {
                return Err(format!(
                    "invalid or duplicate {kind} declaration: {words:?}"
                ));
            }
        }
        for &name in out
            .layouts
            .keys()
            .chain(out.handles.values().map(|handle| &handle.owner))
        {
            if !out.owners.contains_key(name) {
                return Err(format!("unknown indexed owner {name}"));
            }
        }
        for name in out.forwards.iter().chain(out.observers.keys()) {
            if out.loans.contains_key(name)
                || (out.observers.contains_key(name) && out.forwards.contains(name))
            {
                return Err(format!("conflicting operation {name}"));
            }
        }
        for &name in &out.forwards {
            if !out.declarations[&key(name)].forwards(&out.handles) {
                return Err(format!("incompatible forwarded handle for {name}"));
            }
        }
        for (&name, &via) in &out.receivers {
            let target = &out.declarations[&key(name)];
            let conversion = &out.declarations[&key(via)];
            if !matches!((out.loans.get(name), out.loans.get(via)),
                (Some(method), Some(conversion)) if method.backing == conversion.backing && !conversion.with_result)
                || !target.same_receiver(conversion, &out.handles)
            {
                return Err(format!("incompatible receiver for {name}"));
            }
        }
        for (&parent, &child) in &out.splits {
            let half = format!("{parent}::half");
            if !out.loans.contains_key(parent)
                || !out.loans.contains_key(child)
                || !out.loans.contains_key(half.as_str())
            {
                return Err(format!("incomplete split protocol for {parent}"));
            }
            let header = |name: &str| &out.declarations[&key(name)];
            if let Some(snapshot) = out.declarations.get(&key(&format!("{parent}::snapshot")))
                && !snapshot.describes(header(parent))
            {
                return Err(format!("incompatible split snapshot for {parent}"));
            }
            if !header(parent).splits_into(
                header(child),
                header(&half),
                header(&format!("{parent}::end_half")),
                header(&format!("{child}::end_half")),
                &out.handles,
            ) {
                return Err(format!("incompatible split contracts for {parent}"));
            }
        }
        for (&name, effect) in &mut out.loans {
            let method = &out.declarations[&key(name)];
            let expiry = &out.declarations[&key(&format!("{name}::on_expiry"))];
            effect.saved = method
                .expiry_arguments(*effect, expiry, &out.handles)
                .ok_or_else(|| format!("incompatible loan and expiry signatures for {name}"))?;
        }
        for generic in out.declarations.keys() {
            let path = names::rust_display_name(generic)
                .ok_or_else(|| format!("unqualified interface name {generic}"))?;
            if let Some(name) = path.strip_suffix("::on_expiry")
                && !out.loans.contains_key(name)
            {
                return Err(format!("undeclared loan for {name}"));
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/languages/rust/standard_library/effects.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    const LOAN: &str = "
        fn C::at<T>(c: &mut C<T>, i: usize) -> &mut T {
        fn C::at::on_expiry<T>(c: &mut C<T>, i: usize, slot: &mut T, before: C<T>) {";

    #[test]
    fn precondition_bindings_are_indexed_by_operation() {
        let declaration =
            r#"predicate Release::allowed in "library/release.click" = requires(Owner::release);"#;
        let catalog = Catalog::read(&[], declaration).unwrap();
        assert_eq!(
            catalog.preconditions["Owner::release"],
            ("library/release.click", "Release::allowed")
        );
        for invalid in [
            r#"predicate Release::allowed in "library/release.click" = ensures(Owner::release);"#,
            r#"predicate Release::allowed in "library/release.click" = requires(Owner::release);
               predicate Second::test in "library/second.click" = requires(Owner::release);"#,
        ] {
            assert!(Catalog::read(&[], invalid).is_err());
        }
    }

    #[test]
    fn each_loan_selects_a_matching_expiry() {
        assert!(Catalog::read(&[LOAN], "loan C::at mutable result;").is_ok());
        for invalid in [
            "",
            "loan C::at shared result;",
            "loan C::at mutable without_result;",
            "loan C::at mutable result; loan C::at mutable result;",
            "loan C::at mutable result; forwards C::at;",
            "loan C::at mutable result; receiver C::at via C::missing;",
            "loan C::missing inherited result;",
        ] {
            assert!(Catalog::read(&[LOAN], invalid).is_err(), "{invalid}");
        }
        let incomplete = "fn C::at<T>(c: &mut C<T>, i: usize) -> &mut T {";
        let wrong = "fn C::at::on_expiry<T>(c: &mut C<T>, i: usize, slot: &mut T, before: D<T>) {";
        for files in [vec![incomplete], vec![incomplete, wrong]] {
            assert!(Catalog::read(&files, "loan C::at mutable result;").is_err());
        }
    }

    #[test]
    fn a_descriptor_observes_the_parent_and_preserves_all_component_types() {
        let method = |head| Declaration::read("", head).unwrap().1;
        let opening = method("C::split<T>(v: &mut C<T>, i: usize) -> (A<T>, B<T>) {");
        assert!(method("C::observe<U>(v: &C<U>, i: usize) -> (A<U>, B<U>) {").describes(&opening));
        for wrong in [
            "C::observe<U>(v: &mut C<U>, i: usize) -> (A<U>, B<U>) {",
            "C::observe<U>(v: &D<U>, i: usize) -> (A<U>, B<U>) {",
            "C::observe<U>(v: &C<U>) -> (A<U>, B<U>) {",
            "C::observe<U>(v: &C<U>, i: usize) -> (B<U>, A<U>) {",
        ] {
            assert!(!method(wrong).describes(&opening));
        }
    }

    #[test]
    fn source_slices_select_ranges_with_the_same_access() {
        for mutable in [false, true] {
            let handle = CATALOG.handles[names::slice_handle(mutable)];
            assert!(handle.range);
            assert_eq!(handle.mutable, mutable);
        }
    }

    #[test]
    fn projections_and_cleanup_are_nominal() {
        let model = r#"indexed Vec in "library/rust/vec.click"
            length click::rust::vec::len element click::rust::vec::get cleanup Vec::drop;"#;
        let drop = "fn Vec::drop<E>(v: Vec<E>) {";
        assert!(Catalog::read(&[drop], model).is_ok());
        assert!(Catalog::read(&["fn Vec::drop<E>(v: VecDeque<E>) {"], model).is_err());
        assert!(
            Catalog::read(
                &[drop],
                r#"indexed Vec in "library/rust/vec.click" length click::rust::vec::len
               element click::rust::deque::item cleanup Vec::drop;"#
            )
            .is_err()
        );
        assert!(names::indexed_path(&["local", "VecDeque"]).is_none());
        let source = names::indexed_path(&["std", "collections", "VecDeque"]).unwrap();
        assert_eq!(
            source.instance("T"),
            CATALOG.owners["VecDeque"].instance("T")
        );
        assert!(!CATALOG.layouts.contains_key(source.name));
    }
}
