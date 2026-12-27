//! References and borrowed iterators can forward a loan and its expiry.
//! Trace copies, reborrows and range conversions, then resolve the call chain
//! once per definition/instance. A crate item's name never grants a loan.
use super::*;
use crate::languages::rust::{
    LoanInput, LoanInterface, charon, names,
    schema::{MirStatement as S, MirTerminator as T},
    standard_library,
};

pub(super) struct ReturnedLoan<'a> {
    /// Block opening the loan, absent on a library or generic instance.
    pub origin: Option<usize>,
    library: &'a Function,
    pub interface: LoanInterface,
    pub expiry: String,
    pub snapshot: Option<usize>,
}

impl<'a> ReturnedLoan<'a> {
    fn library(f: &'a Function) -> Option<Self> {
        let expiry = standard_library::on_expiry(f)?;
        Some(Self {
            origin: None,
            library: f,
            interface: LoanInterface {
                operation: f.name.clone(),
                inputs: if standard_library::detached_result(f) {
                    Vec::new()
                } else {
                    (0..f.parameters.len()).map(LoanInput::Parameter).collect()
                },
                transparent: true,
            },
            expiry,
            snapshot: standard_library::expiry_snapshot(f).map(|_| 0),
        })
    }
}

pub(super) struct FunctionIndex<'a> {
    pub carriers: BTreeSet<&'a str>,
    pub functions: BTreeMap<&'a str, &'a Function>,
    pub returns: BTreeMap<String, ReturnedLoan<'a>>,
    pub companions: BTreeMap<String, Function>,
}

/// Index borrowed fields from the source types before boxes and
/// references are lowered to identical pointer types. Follow reverse
/// containment edges so declaration order and nesting do not matter.
fn carriers(export: &RustExport) -> BTreeSet<&str> {
    let mut parents = BTreeMap::<&str, Vec<&str>>::new();
    let mut pending = Vec::new();
    for item in &export.enums {
        for field in item.variants.iter().flat_map(|v| &v.fields) {
            crate::instrumentation::record_deterministic_work(1);
            match field {
                Type::Reference { .. } if !field.is_wide_reference() => {
                    pending.push(item.name.as_str())
                }
                Type::Enum { name } => parents.entry(name).or_default().push(&item.name),
                _ => {}
            }
        }
    }
    let mut result = BTreeSet::new();
    while let Some(name) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if result.insert(name)
            && let Some(outer) = parents.remove(name)
        {
            pending.extend(outer);
        }
    }
    result
}

impl<'a> FunctionIndex<'a> {
    pub fn new(export: &'a RustExport) -> Result<Self, String> {
        let mut index = Self {
            carriers: carriers(export),
            functions: BTreeMap::new(),
            returns: BTreeMap::new(),
            companions: BTreeMap::new(),
        };
        for f in &export.functions {
            // Only an optional reference and a borrowed iterator have
            // a single supported backing loan among aggregate results.
            if f.core_method.is_none()
                && (matches!(&f.return_type, Type::Borrowed {constructor, ..} if !matches!(constructor.as_str(), "Iter" | "IterMut"))
                    || matches!(&f.return_type, Type::Enum {name} if index.carriers.contains(name.as_str()) && f.return_type.optional_loan_element().is_none()))
            {
                return Err(located(
                    &export.logical_source,
                    f,
                    "unsupported Rust construct: returning a loan inside a value".into(),
                ));
            }
            if index.functions.insert(&f.name, f).is_some() {
                return Err("duplicate Rust function name".into());
            }
            if let Some(loan) = ReturnedLoan::library(f) {
                index.returns.insert(f.name.clone(), loan);
            }
        }
        for f in &export.functions {
            if (matches!(
                f.return_type,
                Type::Reference { .. } | Type::Borrowed { .. }
            ) || f.return_type.optional_loan_element().is_some())
                && !f.return_type.is_wide_reference()
                && f.core_method.is_none()
                && !index.returns.contains_key(&f.name)
            {
                index.resolve(f).map_err(|e| {
                    let message = if e == NO_ORIGIN && matches!(f.return_type, Type::Borrowed { .. }) {
                        "unsupported Rust construct: a returned iterator must forward a single loan with its original arguments".into()
                    } else if e == NO_ORIGIN && f.return_type.optional_loan_element().is_some() {
                        "unsupported Rust construct: returning a loan inside a value requires one forwarded optional element loan".into()
                    } else { e };
                    located(&export.logical_source, f, message)
                })?;
            }
        }
        Ok(index)
    }

    fn resolve(&mut self, mut f: &'a Function) -> Result<(), String> {
        let mut path = Vec::new();
        let mut seen = BTreeSet::new();
        let root = loop {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(loan) = self.returns.get(&f.name) {
                break loan;
            }
            if !seen.insert(&f.name) {
                return Err("unsupported Rust construct: recursive reference loan".into());
            }
            let (call, source) = match f.instance_of.as_deref() {
                Some(generic) => (None, generic),
                None => {
                    let (call, callee) = returned_call(f, &self.functions)?;
                    (Some(call), callee)
                }
            };
            let callee = self.functions.get(source).copied().ok_or(NO_ORIGIN)?;
            let compatible = match &call {
                Some(call) => call.matches(f, callee),
                None => f.parameters.len() == callee.parameters.len(),
            };
            if !compatible {
                return Err(NO_ORIGIN.into());
            }
            path.push((f, call));
            f = callee;
        };
        let library = root.library;
        // A cursor's item also depends on the live range and its saved
        // cursor. A single forwarded call cannot export that second loan.
        if standard_library::detached_result(library) {
            return Err("unsupported Rust construct: returning a loan inside a value with a detached backing".into());
        }
        let (generic, arguments) = names::split_type_arguments(&library.name);
        if arguments != [element(library)?] {
            return Err(NO_ORIGIN.into());
        }
        let (expiry_path, _) = names::split_type_arguments(&root.expiry);
        let mut inputs = root.interface.inputs.clone();
        let mut transparent = root.interface.transparent;
        for (f, forwarding) in path.into_iter().rev() {
            crate::instrumentation::record_deterministic_work(1);
            // Compose argument positions once at this link. Callers never
            // have to walk the definitions behind their callee.
            if let Some(call) = &forwarding {
                transparent &= call.transparent;
                for input in &mut inputs {
                    if let LoanInput::Parameter(position) = *input {
                        *input = call.inputs[position];
                    }
                }
            }
            let snapshot = match (standard_library::expiry_snapshot(library), inputs.first()) {
                (Some(_), Some(LoanInput::Parameter(p))) => Some(*p),
                (Some(_), _) => return Err(NO_ORIGIN.into()),
                (None, _) => None,
            };
            let ty = element(f)?;
            let mut operation = generic.clone();
            let mut expiry = expiry_path.clone();
            names::push_type_argument(&mut operation, &ty);
            names::push_type_argument(&mut expiry, &ty);
            // A generic call may be the only use of this element type.
            // Declare its companion just once, at the concrete input types.
            if let Some(existing) = self.functions.get(expiry.as_str()) {
                if standard_library::library_generic(existing).is_none() {
                    return Err("colliding Rust loan companion".into());
                }
            } else {
                self.companions.entry(expiry.clone()).or_insert_with(|| {
                    let mut instance = library.clone();
                    instance.return_type = f.return_type.clone();
                    for (parameter, &argument) in instance.parameters.iter_mut().zip(&inputs) {
                        let mut ty = input_type(f, argument).clone();
                        // A shared reborrow of a mutable input still uses
                        // the operation's shared companion.
                        if let (
                            Type::Reference { mutable, .. },
                            Type::Reference {
                                mutable: actual, ..
                            },
                        ) = (&parameter.value_type, &mut ty)
                        {
                            *actual = *mutable;
                        }
                        parameter.value_type = ty;
                    }
                    charon::expiry_declaration(&instance, &expiry)
                });
            }
            self.returns.insert(
                f.name.clone(),
                ReturnedLoan {
                    origin: forwarding.map(|call| call.block),
                    library,
                    interface: LoanInterface {
                        operation,
                        inputs: inputs.clone(),
                        transparent,
                    },
                    expiry,
                    snapshot,
                },
            );
        }
        Ok(())
    }
}

const NO_ORIGIN: &str = "unsupported Rust construct: a returned reference must forward a single loan with its original arguments";

fn input_type(f: &Function, input: LoanInput) -> &Type {
    match input {
        LoanInput::Parameter(index) => &f.parameters[index].value_type,
        LoanInput::Usize(_) => &Type::Usize,
    }
}

fn accepts(expected: &Type, input: &Type) -> bool {
    input == expected
        || matches!((expected, input),
        (Type::Reference { mutable: false, pointee: target },
         Type::Reference { mutable: true, pointee }) if target == pointee)
}

fn element(f: &Function) -> Result<String, String> {
    let pointee = match &f.return_type {
        Type::Reference { pointee, .. } => pointee,
        Type::Borrowed { element, .. } => element,
        Type::Enum { .. } => {
            return f
                .return_type
                .optional_loan_element()
                .ok_or_else(|| NO_ORIGIN.into());
        }
        _ => return Err(NO_ORIGIN.into()),
    };
    pointee.resource_type_name().ok_or_else(|| NO_ORIGIN.into())
}

enum Definition<'a> {
    Copy(&'a E),
    Call(usize),
}

/// Only a copy or move of the handle or a reborrow of its whole referent
/// identifies the same slot. Reading through it, or taking a field
/// address, does not transfer the loan to the result.
fn local(mut expr: &E) -> Option<&MirLocalId> {
    loop {
        crate::instrumentation::record_deterministic_work(1);
        match expr {
            E::Local { name } => return Some(name),
            E::Borrow { place, .. } => {
                let E::Deref { reference, .. } = place.as_ref() else {
                    return None;
                };
                expr = reference;
            }
            _ => return None,
        }
    }
}

struct Forwarding {
    block: usize,
    inputs: Vec<LoanInput>,
    transparent: bool,
}

impl Forwarding {
    fn matches(&self, f: &Function, callee: &Function) -> bool {
        self.inputs.len() == callee.parameters.len()
            && self
                .inputs
                .iter()
                .zip(&callee.parameters)
                .all(|(input, p)| accepts(&p.value_type, input_type(f, *input)))
    }
}

fn returned_call<'a>(
    f: &'a Function,
    functions: &BTreeMap<&str, &Function>,
) -> Result<(Forwarding, &'a str), String> {
    let mir = f.mir.as_ref().ok_or(NO_ORIGIN)?;
    let mut definitions = BTreeMap::new();
    let mut define = |name, value| {
        definitions
            .entry(name)
            .and_modify(|old| *old = None)
            .or_insert(Some(value));
    };
    // Only direct forwarding can keep the operation's intact transfer.
    // A store, another call (including drop), or any other computation
    // requires a fresh proof of the output and can change its contents.
    let mut transparent = true;
    let mut calls = 0;
    for (block, node) in mir.blocks.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        for statement in &node.statements {
            crate::instrumentation::record_deterministic_work(1);
            match statement {
                S::Assign {
                    target: E::Local { name },
                    value,
                    ..
                } => {
                    transparent &= local(value).is_some();
                    define(name, Definition::Copy(value));
                }
                S::Site { .. } | S::BeginStorage { .. } | S::EndStorage { .. } => {}
                _ => transparent = false,
            }
        }
        match &node.terminator {
            T::Call {
                destination: Some(name),
                owned_arguments,
                ..
            } => {
                transparent &= owned_arguments.is_empty();
                calls += 1;
                define(name, Definition::Call(block));
            }
            T::Return | T::Goto { .. } | T::Unreachable => {}
            _ => transparent = false,
        }
    }
    let mut name = &mir.return_place;
    let mut expected = &f.return_type;
    let (block, callee, arguments) = loop {
        crate::instrumentation::record_deterministic_work(1);
        match definitions.remove(name).flatten().ok_or(NO_ORIGIN)? {
            Definition::Call(block) => {
                // slice::iter reuses its input loan. Follow the actual MIR
                // operand back to the call that suspended the vector.
                let T::Call {
                    function: MirCallee::Direct(target),
                    arguments,
                    ..
                } = &mir.blocks[block].terminator
                else {
                    return Err(NO_ORIGIN.into());
                };
                let method = functions.get(target.as_str()).ok_or(NO_ORIGIN)?;
                if &method.return_type != expected {
                    return Err(NO_ORIGIN.into());
                }
                if !standard_library::forwards_range(method) {
                    break (block, target.as_str(), arguments);
                }
                let ([receiver], [parameter]) =
                    (arguments.as_slice(), method.parameters.as_slice())
                else {
                    return Err(NO_ORIGIN.into());
                };
                expected = &parameter.value_type;
                name = local(receiver).ok_or(NO_ORIGIN)?;
            }
            Definition::Copy(value) => name = local(value).ok_or(NO_ORIGIN)?,
        }
    };
    // Preserve only values known at the call boundary. In particular a
    // local calculation must not be mistaken for the caller's index.
    let parameters = f
        .parameters
        .iter()
        .enumerate()
        .map(|(index, p)| (&p.name, index))
        .collect::<BTreeMap<_, _>>();
    let mut inputs = Vec::new();
    for mut arg in arguments {
        let source = loop {
            crate::instrumentation::record_deterministic_work(1);
            if let E::UsizeInteger { value }
            | E::UnsignedInteger {
                value,
                value_type: Type::Usize,
            } = arg
            {
                break LoanInput::Usize(*value);
            }
            let name = local(arg).ok_or(NO_ORIGIN)?;
            if let Some(&index) = parameters.get(name) {
                if definitions.contains_key(name) {
                    return Err(NO_ORIGIN.into());
                }
                break LoanInput::Parameter(index);
            }
            let Some(Definition::Copy(value)) = definitions.remove(name).flatten() else {
                return Err(NO_ORIGIN.into());
            };
            arg = value;
        };
        inputs.push(source);
    }
    Ok((
        Forwarding {
            block,
            inputs,
            transparent: transparent && calls == 1,
        },
        callee,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::rust::{
        schema::{MirBlock, Place, Span},
        test_support::{mir_function, return_call_fixture},
    };

    fn wrapper(name: &str, target: &str) -> Function {
        let reference = |value| Type::Reference {
            mutable: false,
            pointee: Box::new(value),
        };
        let place = |name: &str, value_type| Place {
            name: name.into(),
            value_type,
            span: Span { line: 1, column: 1 },
        };
        let parameters = vec![
            place(
                "v",
                reference(Type::Vec {
                    element: Box::new(Type::U32),
                }),
            ),
            place("i", Type::Usize),
        ];
        let block = |terminator| MirBlock {
            statements: vec![],
            terminator,
            terminator_site: None,
        };
        let call = T::Call {
            function: target.into(),
            arguments: parameters
                .iter()
                .map(|p| E::Local {
                    name: p.name.clone(),
                })
                .collect(),
            owned_arguments: vec![],
            destination: Some("__rust_mir_0".into()),
            result: None,
            target: 1,
        };
        Function {
            return_type: reference(Type::U32),
            ..mir_function(
                name,
                parameters,
                vec![],
                vec![block(call), block(T::Return)],
            )
        }
    }

    fn library() -> Function {
        let mut name = names::path_name(&["Vec", "index"]);
        names::push_type_argument(&mut name, "u32");
        Function {
            core_method: Some("Vec::index".into()),
            external: true,
            mir: None,
            ..wrapper(&name, "")
        }
    }

    #[test]
    fn returning_a_reference_requires_one_resolved_loan() {
        let mut export = return_call_fixture("x");
        let operation = library();
        let mut f = wrapper("slot", &operation.name);
        let mir = f.mir.as_mut().unwrap();
        mir.blocks[1].statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::Local {
                name: "alternative".into(),
            },
        });
        export.functions = vec![operation, f];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains(NO_ORIGIN)
        );
        export.functions = vec![wrapper("a", "b"), wrapper("b", "a")];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains("recursive reference loan")
        );
        let mut impostor = library();
        impostor.core_method = None;
        export.functions = vec![wrapper("slot", &impostor.name), impostor];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains(NO_ORIGIN)
        );
    }

    mod scaling_tests {
        include!("../../../scaling_tests/languages/rust/lowering/returned_loans.rs");
    }
}
