//! Experimental safe Rust imports, compiler-owned extraction and direct kernel lowering.
pub mod borrow_frontiers;
mod cargo;
mod charon;
mod crate_inputs;
mod import;
pub(crate) mod lowering;
pub mod names;
mod profile;
mod registry;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
pub(crate) use registry::{CargoUnit, manifest_source};
mod runtime;
pub mod schema;
pub mod source_statements;
pub mod standard_library;
mod symbols;
pub(crate) use crate_inputs::CrateConfig;
pub use import::PreparedRustImport;
pub(crate) use import::{UnitConfig, load_unit, prepare_unit};

/// Preserve source types for ownership. A box and a borrowed pointer can
/// have the same logical type inside an enum but different resources.
#[derive(Clone, Debug)]
pub struct EnumInstance {
    pub value_type: crate::kernel::TypeParameterName,
    pub declaration: schema::Enum,
}

pub type EnumInstances = std::collections::BTreeMap<String, EnumInstance>;

/// The value of an argument to the operation opening a returned loan.
/// Both the contract and the expiry call use this same substitution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanInput {
    Parameter(usize),
    Usize(u64),
    Computed(std::sync::Arc<LoanCalculation>),
}

/// A pure expression over the values captured at the call boundary.
/// The definition still executes and proves the Rust panic checks.
#[derive(Debug, PartialEq, Eq)]
pub struct LoanCalculation {
    pub operator: LoanOperator,
    pub left: LoanInput,
    pub right: LoanInput,
    // Bound the size *after* substitution, before writing either tree.
    pub(super) depth: usize,
    pub(super) operations: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoanOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}

/// Where the implicit resources of a Rust loan result come from.
#[derive(Clone, Debug)]
pub struct LoanInterface {
    pub second: Option<Box<LoanInterface>>,
    pub operation: String,
    pub inputs: Vec<LoanInput>,
    /// The original call is the only effect on the entire forwarding path.
    pub transparent: bool,
}

/// The exact Rust instances in scope, keyed by their importer names.
/// A primitive has a carrier but no public constructor declaration.
#[derive(Clone, Debug, Default)]
pub struct ValueTypes {
    pub carriers: std::collections::BTreeMap<String, crate::kernel::TypeParameterName>,
    pub enums: EnumInstances,
    /// Definition to the library operation whose loan it returns.
    pub returned_loans: std::collections::BTreeMap<String, LoanInterface>,
    /// Companion instances reached only through a generic function.
    loan_companions: std::collections::BTreeSet<String>,
}

/// Prepare the same contract-facing execution package as the other typed frontend.
pub(crate) fn prepare_execution(
    import: &PreparedRustImport,
) -> Result<std::sync::Arc<crate::languages::PreparedExecution>, String> {
    let ((mut functions, layouts), rust_types) =
        lowering::lower_with_types(import.export(), Some(import.identity()))?;
    for function in &mut functions {
        function.interface_only = import.assumes(function.source_name());
    }
    let (contracts, mut library_models) = standard_library::contracts(import.export());
    library_models.extend(rust_types.loan_companions.iter().cloned());
    Ok(std::sync::Arc::new(crate::languages::PreparedExecution {
        value_layouts: lowering::value_layouts(import.export())?,
        functions,
        layouts,
        library_contracts: enum_declarations(import.export()) + &contracts,
        library_models,
        record_spellings: Default::default(),
        cpp_virtual_methods: Default::default(),
        cpp_record_paths: Default::default(),
        overload_paths: Default::default(),
        rust_types,
        // An instance's block is written out from its generic function's.
        rust_copy_parameters: import
            .export()
            .functions
            .iter()
            .filter(|function| function.instance_of.is_none() && function.core_method.is_none())
            .map(|function| (function.name.clone(), function.copy_parameters.clone()))
            .collect(),
        rust_binding_conversions: import
            .export()
            .functions
            .iter()
            .filter_map(|function| function.mir.as_ref())
            .flat_map(|mir| &mir.blocks)
            .filter_map(|block| match &block.terminator {
                schema::MirTerminator::Call {
                    function: schema::MirCallee::Binding { binding },
                    ..
                } => {
                    crate::instrumentation::record_deterministic_work(1);
                    Some(binding.conversion.clone())
                }
                _ => None,
            })
            .collect(),
        cpp_binding_conversions: Default::default(),
    }))
}

/// The `spec enum` each crate enum is to its sidecar: the same name, its
/// variants in declaration order, and each field by its Rust type, so a
/// contract constructs and matches the values the program does. A struct
/// variant's fields are positional, `Shape::Rect(width, height)`.
fn enum_declarations(export: &schema::RustExport) -> String {
    let mut declarations = String::new();
    // An instance of a library enum is declared by the library.
    for declared in export
        .enums
        .iter()
        .filter(|declared| declared.generic.is_none())
    {
        declarations.push_str(&format!("\nspec enum {} {{\n", declared.name));
        for variant in &declared.variants {
            declarations.push_str("    ");
            declarations.push_str(&variant.name);
            if !variant.fields.is_empty() {
                let fields = variant
                    .fields
                    .iter()
                    .map(|field| {
                        field
                            .scalar_name()
                            .expect("the importer admits only scalar enum fields")
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                declarations.push_str(&format!("({fields})"));
            }
            declarations.push_str(",\n");
        }
        declarations.push_str("}\n");
    }
    declarations
}
