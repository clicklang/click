use super::*;
use crate::instrumentation::measure_deterministic_work;

/// The number of written uses affects output arity, never the number of
/// times a type application is substituted. Unselected declarations cost
/// no work at instantiation.
#[test]
fn substitution_is_per_operation_and_environment() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = vec![];
    for size in [16, 64, 256] {
        let parameters = ["T".to_string()];
        let use_t = Field::App("Inner", vec![Field::Name("T")]);
        let fields = vec![use_t.clone(); size];
        let names: Vec<_> = (0..size).map(|i| format!("Extra{i:03}")).collect();
        let inners = [Field::Name("T")];
        let mut inputs = vec![
            DatatypeDeclaration::primitive("Payload", &parameters),
            DatatypeDeclaration::model("Outer", &parameters, vec![("Wide", &fields)]),
            DatatypeDeclaration::model("Inner", &parameters, vec![("Item", &inners)]),
        ];
        for name in &names {
            inputs.push(DatatypeDeclaration::model(
                name,
                &parameters,
                vec![("Other", &inners)],
            ));
        }
        let (environment, compiled) =
            measure_deterministic_work(|| DatatypeDeclarations::new(inputs).unwrap());
        let declaration = &environment.declarations["Outer"];
        let (values, substitution) =
            measure_deterministic_work(|| declaration.substitute(&[Value::Integer]).unwrap());
        assert_eq!(values.len(), 2);
        let select = || environment.instantiate("Outer", &[Value::Integer]).unwrap();
        // A diagnostic can observe an instance before its first use.
        crate::instrumentation::without_charging(select);
        let (output, wide) = measure_deterministic_work(select);
        let (again, repeated) = measure_deterministic_work(select);
        assert_eq!(again, output);
        assert!(repeated > 0 && repeated < wide);
        crate::kernel::begin_load_origin_epoch();
        crate::instrumentation::without_charging(select);
        let (_, next_function) = measure_deterministic_work(select);
        assert_eq!(wide, next_function);
        assert_eq!(measure_deterministic_work(select).1, repeated);
        assert_eq!(output.variants()[0].fields.len(), size);
        assert!(
            output.variants()[0]
                .fields
                .iter()
                .all(|field| field == &values[1])
        );
        let (_, lookup) = measure_deterministic_work(|| {
            environment.instantiate("Inner", &[Value::Integer]).unwrap()
        });
        let leaf = environment
            .instantiate("Payload", &[Value::Integer])
            .unwrap();
        let key = leaf.value_type();
        let (selected, opaque) = measure_deterministic_work(|| {
            let wrapper = environment
                .instantiate("Inner", std::slice::from_ref(&key))
                .unwrap();
            wrapper.resolve_nested_type(&key)
        });
        assert_eq!(selected, Some(leaf));
        assert!(opaque > 0);
        assert!(compiled >= size && wide >= size && substitution > 0 && lookup > 0);
        samples.push((compiled, wide, substitution, lookup, repeated, opaque));
    }
    assert!(
        samples.windows(2).all(|pair| {
            let [a, b] = pair else { unreachable!() };
            b.0 <= 5 * a.0 && b.1 <= 5 * a.1 && a.2 == b.2 && a.3 == b.3 && a.4 == b.4 && a.5 == b.5
        }),
        "{samples:?}"
    );
}

/// Only the last type stores a T. Its requirement must propagate once
/// around the whole recursive group, without making U live or reopening
/// any declaration when a use site asks for the first type's bound.
#[test]
fn stored_parameter_requirements_cross_a_recursive_group_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let samples = [16, 64, 256].map(|size| {
        let parameters = ["T".to_string(), "U".to_string()];
        let names: Vec<_> = (0..size).map(|i| format!("Node{i:03}")).collect();
        let fields: Vec<_> = (0..size)
            .map(|i| {
                let mut fields = vec![Field::App(
                    &names[(i + 1) % size],
                    vec![Field::Name("T"), Field::Name("U")],
                )];
                if i + 1 == size {
                    fields.push(Field::Name("T"));
                }
                fields
            })
            .collect();
        let empty: &[Field] = &[];
        let inputs = names
            .iter()
            .zip(&fields)
            .map(|(name, fields)| {
                DatatypeDeclaration::model(
                    name,
                    &parameters,
                    vec![("End", empty), ("Next", fields)],
                )
            })
            .collect();
        let (env, build) =
            measure_deterministic_work(|| DatatypeDeclarations::new(inputs).unwrap());
        let (required, lookup) =
            measure_deterministic_work(|| env.packable_parameters(&names[0], 2).unwrap());
        assert_eq!(required, &[0]);
        (build, lookup)
    });
    assert!(
        samples.windows(2).all(|pair| {
            let (a, x) = pair[0];
            let (b, y) = pair[1];
            a > 0 && b <= 5 * a && x > 0 && x == y
        }),
        "{samples:?}"
    );
}
