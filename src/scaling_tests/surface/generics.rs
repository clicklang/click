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
