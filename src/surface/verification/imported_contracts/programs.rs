//! Compares the lowered captures of two C++ or Rust programs. The frontends
//! name a function or type by its declaration, so a name in both programs is
//! meant to be one thing, and the captures decide whether it is.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::record_step;
use crate::languages::interface::ImportedFunction;
use crate::languages::{PreparedExecution, PreparedProgram, SourceLanguage, display_source_names};

/// Refuses two programs that give one type name different meanings. Work is
/// linear in the types the imported program holds.
pub(super) fn declare_alike(
    our_program: &PreparedProgram,
    ours: &PreparedExecution,
    their_program: &PreparedProgram,
) -> Result<(), String> {
    // A Rust name holds its crate, so no C++ declaration has it.
    if our_program.language() != their_program.language() {
        return Ok(());
    }
    let theirs = their_program.prepare_execution()?;
    let refuse = |name: &str| {
        let display = theirs
            .cpp_record_paths
            .get(name)
            .cloned()
            .unwrap_or_else(|| display_source_names(name).into_owned());
        Err(format!(
            "the two sidecars' sources declare `{display}` differently"
        ))
    };
    for (name, layout) in theirs.layouts.iter() {
        record_step();
        if ours.layouts.get(name).is_some_and(|kept| kept != layout) {
            return refuse(name);
        }
    }
    for (name, methods) in &theirs.cpp_virtual_methods {
        record_step();
        if (ours.cpp_virtual_methods.get(name))
            .is_some_and(|kept| kept.is_none() || kept != methods)
        {
            return refuse(name);
        }
    }
    for (spelling, name) in &theirs.record_spellings {
        record_step();
        if (ours.record_spellings.get(spelling)).is_some_and(|kept| kept != name) {
            return refuse(spelling);
        }
    }
    if let (PreparedProgram::Rust(ours), PreparedProgram::Rust(theirs)) =
        (our_program, their_program)
    {
        let enums = (ours.export().enums.iter())
            .map(|declared| (declared.name.as_str(), declared))
            .collect::<BTreeMap<_, _>>();
        for declared in &theirs.export().enums {
            record_step();
            if (enums.get(declared.name.as_str())).is_some_and(|kept| *kept != declared) {
                return refuse(&declared.name);
            }
        }
        // A `repr` changes an enum's size and not its declaration, so each
        // program states the size of every value type it names. A type only
        // one of them states has the same size in the other.
        let layouts = (ours.export().value_layouts.iter())
            .map(|layout| (&layout.value_type, layout))
            .collect::<BTreeMap<_, _>>();
        for layout in &theirs.export().value_layouts {
            record_step();
            if (layouts.get(&layout.value_type)).is_some_and(|kept| *kept != layout) {
                let name = layout.value_type.resource_type_name();
                return refuse(name.as_deref().unwrap_or("a value type"));
            }
        }
    }
    Ok(())
}

/// One imported program's functions, by importer name, with those already
/// shown to be this sidecar's own.
struct Theirs {
    execution: Arc<PreparedExecution>,
    by_name: BTreeMap<String, usize>,
    same: BTreeSet<String>,
}

/// The imported programs compared so far, by module.
#[derive(Default)]
pub(super) struct Compared {
    ours: BTreeMap<String, usize>,
    theirs: BTreeMap<String, Theirs>,
}

fn index(execution: &PreparedExecution) -> BTreeMap<String, usize> {
    (execution.functions.iter().enumerate())
        .map(|(position, function)| (function.name().to_owned(), position))
        .collect()
}

impl Compared {
    /// Shows that `function` of this sidecar's program is the one of its name
    /// in the program of `module`: the same body, reaching the same
    /// functions. Each function of a program is compared once.
    pub(super) fn same_function(
        &mut self,
        our_program: &PreparedProgram,
        ours: &PreparedExecution,
        module: &str,
        program: &PreparedProgram,
        function: &ImportedFunction,
    ) -> Result<(), String> {
        if self.ours.is_empty() {
            self.ours = index(ours);
        }
        if !self.theirs.contains_key(module) {
            let execution = program.execution_comparable_with(our_program)?;
            let by_name = index(&execution);
            let theirs = Theirs {
                execution,
                by_name,
                same: BTreeSet::new(),
            };
            self.theirs.insert(module.to_owned(), theirs);
        }
        let theirs = self.theirs.get_mut(module).expect("inserted above");
        let display = |name: &str| display_source_names(name).into_owned();
        if !theirs.by_name.contains_key(function.name()) {
            // The crate's own sources declare a Rust function that no source
            // here defines, under the path the contract names.
            if function.prelowered_kernel_function().is_none()
                && program.language() == SourceLanguage::Rust
            {
                return Ok(());
            }
            return Err(format!(
                "`{module}` verifies no `{}` with this declaration",
                display(function.name())
            ));
        }
        let mut pending = vec![function.name().to_owned()];
        while let Some(name) = pending.pop() {
            if theirs.same.contains(&name) {
                continue;
            }
            record_step();
            // Neither program lists a library operation, whose meaning is Click's.
            let (left, right) = match (self.ours.get(&name), theirs.by_name.get(&name)) {
                (Some(&left), Some(&right)) => (left, right),
                (None, None) => continue,
                (Some(_), None) | (None, Some(_)) => {
                    return Err(format!(
                        "only one of the two sidecars' sources declares `{}`",
                        display(&name)
                    ));
                }
            };
            let left = &ours.functions[left];
            let right = &theirs.execution.functions[right];
            let same = match (
                left.prelowered_kernel_function(),
                right.prelowered_kernel_function(),
            ) {
                // Each file can define its own function of the name.
                (Some(body), Some(_)) => {
                    pending.extend(crate::kernel::program_function_callees(body));
                    left.same_definition_apart_from_uses(right)
                }
                _ => left.declares_same_cpp_function(right) && left.declares_same_interface(right),
            };
            if !same {
                return Err(format!(
                    "the two sidecars' sources define `{}` differently",
                    display(&name)
                ));
            }
            theirs.same.insert(name);
        }
        Ok(())
    }
}
