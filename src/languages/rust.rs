//! Experimental safe Rust imports, compiler-owned extraction and direct kernel lowering.
pub mod borrow_frontiers;
mod cargo;
mod charon;
mod crate_inputs;
mod import;
mod loans;
pub use loans::{
    LoanBacking, LoanCalculation, LoanCall, LoanCarrier, LoanComponent, LoanDeclarations,
    LoanExpiry, LoanField, LoanInput, LoanOpening, LoanOperator, LoanPath, LoanProduct,
    LoanProjection, LoanResult, LoanTarget, Reborrow, ReturnedLoan,
};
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

/// Declaration information for selecting a consuming operation. Shared
/// with the sidecar parser alongside the type layouts.
#[derive(Clone, Debug, Default)]
pub struct Destructors {
    /// Address-taking methods may require access to separate memory.
    pub records: std::collections::BTreeMap<String, schema::RecordDrop>,
    /// Methods a generic contract can name, without a direct call.
    pub contract_methods: std::collections::BTreeSet<String>,
}

impl Destructors {
    /// Resolve a method named by a proof selector at the source receiver.
    pub fn record_method(&self, record: &str, method: &str) -> Option<String> {
        self.records
            .get(record)?
            .targets(record)
            .find(|target| target.method() == method)
            .map(|target| target.contract_name())
    }
}

/// The exact Rust instances in scope, keyed by their importer names.
/// A primitive has a carrier but no public constructor declaration.
#[derive(Clone, Debug, Default)]
pub struct ValueTypes {
    pub carriers: std::collections::BTreeMap<String, crate::kernel::TypeParameterName>,
    pub enums: EnumInstances,
    pub destructors: std::sync::Arc<Destructors>,
    /// Shared with the parser after lowering the definitions and their callers.
    pub returned_loans: std::sync::Arc<std::collections::BTreeMap<String, LoanResult>>,
    pub loan_declarations: LoanDeclarations,
    /// Companion instances reached only through a generic function.
    loan_companions: std::collections::BTreeSet<String>,
}

/// Prepare the same contract-facing execution package as the other typed frontend.
pub(crate) fn prepare_execution(
    import: &PreparedRustImport,
) -> Result<std::sync::Arc<crate::languages::PreparedExecution>, String> {
    let ((mut functions, layouts), rust_types) = lowering::lower_with_types(
        import.export(),
        Some(import.identity()),
        import.loan_declarations(),
    )?;
    for function in &mut functions {
        function.interface_only = import.assumes(function.source_name());
    }
    let (contracts, mut library_models) = standard_library::contracts(import.export());
    library_models.extend(rust_types.loan_companions.iter().cloned());
    Ok(std::sync::Arc::new(crate::languages::PreparedExecution {
        value_layouts: lowering::value_layouts(import.export())?,
        functions,
        layouts,
        library_contracts: enum_declarations(import.export())? + &contracts,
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
fn enum_declarations(export: &schema::RustExport) -> Result<String, String> {
    let mut declarations = String::new();
    // An instance uses the generic declaration, even if two of its
    // arguments have the same program representation.
    let plain = export
        .enums
        .iter()
        .filter(|declared| declared.generic.is_none())
        .map(|declared| (&declared.name, &[][..], &declared.variants));
    let generic = export
        .enum_templates
        .iter()
        .map(|(name, template)| (name, template.parameters.as_slice(), &template.variants));
    for (name, parameters, variants) in plain.chain(generic) {
        declarations.push_str(&format!("\nspec enum {name}"));
        if !parameters.is_empty() {
            declarations.push_str(&format!("<{}>", parameters.join(", ")));
        }
        declarations.push_str(" {\n");
        for variant in variants {
            declarations.push_str("    ");
            declarations.push_str(&variant.name);
            if !variant.fields.is_empty() {
                let fields = variant
                    .fields
                    .iter()
                    .map(|field| {
                        if let schema::Type::Reference { mutable, pointee } = field {
                            // A spec field holds a pointer value. Only the
                            // loan contract supplies permission to read it.
                            if let schema::Type::Parameter { name } = pointee.as_ref() {
                                return Ok(format!("{name}*"));
                            }
                            let ty = pointee
                                .resource_type_name()
                                .ok_or("unnamed Rust reference field")?;
                            let qualifier = if *mutable { "mut" } else { "const" };
                            return Ok(format!(
                                "*{qualifier} {}",
                                names::contract_type_argument(&ty)
                            ));
                        }
                        let ty = field
                            .resource_type_name()
                            .ok_or("unnamed Rust enum field")?;
                        Ok::<_, String>(names::contract_type_argument(&ty).into_owned())
                    })
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", ");
                declarations.push_str(&format!("({fields})"));
            }
            declarations.push_str(",\n");
        }
        declarations.push_str("}\n");
    }
    Ok(declarations)
}
