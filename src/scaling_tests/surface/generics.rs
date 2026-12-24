// Scaling tests of src/surface/generics.rs.
use super::*;

#[test]
fn bounds_visit_only_the_selected_type_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let functions = ClickFunctionEnvironment::new(&[]);
    let declarations = functions.datatypes().unwrap();
    let mut bounds = TypeBounds::new();
    let mut substitution = TypeSubstitution::new();
    let mut allowed = TypeBounds::new();
    let measure = |bounds: &TypeBounds, substitution: &TypeSubstitution, allowed: &TypeBounds| {
        crate::instrumentation::measure_deterministic_work(|| {
            check_bounds(
                bounds,
                substitution,
                declarations,
                &functions.bounds,
                allowed,
            )
        })
    };
    for size in [4, 16, 64, 256] {
        for i in bounds.len()..size {
            let name = format!("T{i:04}");
            bounds.insert(name.clone(), TypeBound::from(["uintn".to_owned()]));
            allowed.insert(name.clone(), TypeBound::from(["uintn".to_owned()]));
            substitution.insert(name.clone(), ClickType::Parameter(name));
        }
        let one = TypeBounds::from([("T0000".to_owned(), TypeBound::from(["uintn".to_owned()]))]);
        let (result, single) = measure(&one, &substitution, &allowed);
        result.unwrap();
        let (result, all) = measure(&bounds, &substitution, &allowed);
        result.unwrap();
        assert!(single > 0 && single < 10 && all <= size * single + 4);
        let last = format!("T{:04}", size - 1);
        allowed.insert(last.clone(), TypeBound::from(["Packable".to_owned()]));
        let (result, failure) = measure(&bounds, &substitution, &allowed);
        assert!(result.unwrap_err().contains(&last));
        assert!(failure <= all + 16);
        allowed.insert(last, TypeBound::from(["uintn".to_owned()]));
    }
}

#[test]
fn logical_type_inference_reads_arguments_without_visiting_variants_or_other_binders() {
    use crate::kernel::{AlgebraicType, AlgebraicVariantType, TypeParameterName};

    let _session = crate::kernel::VerificationSession::enter();
    let p = ClickType::Parameter("P".into());
    let allowed = BTreeSet::from(["P"]);
    let mut samples = Vec::new();
    for count in [1, 16, 256] {
        let variants = (0..count)
            .map(|i| AlgebraicVariantType {
                name: format!("V{i}"),
                fields: vec![],
            })
            .collect::<Vec<_>>();
        let slot = AlgebraicType::with_imports(
            "Slot".into(),
            vec![AlgebraicValueType::Program(
                crate::kernel::ProgramType::UInt32,
            )],
            variants.into(),
            [],
        )
        .unwrap();
        let argument = ClickType::Program(InterfaceType::Parameter(TypeParameterName::of(&slot)));
        let mut inferred = (0..count)
            .map(|i| (format!("T{i}"), ClickType::Integer))
            .collect::<TypeSubstitution>();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            unify_click_type(&p, &argument, &allowed, &mut inferred)
        });
        result.unwrap();
        assert_eq!(
            inferred["P"],
            click_type_from_algebraic_value_type(&slot.value_type())
        );
        samples.push(work);
    }
    assert!(samples[0] > 0);
    assert_eq!(samples, vec![samples[0]; 3]);
}
