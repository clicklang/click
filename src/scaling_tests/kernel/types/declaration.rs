use super::*;
use crate::instrumentation::measure_deterministic_work;

/// The number of written uses affects output arity, never the number of
/// times a type application is substituted. Unselected declarations cost
/// no work at instantiation.
#[test]
fn substitution_is_per_operation_and_environment() {
    let mut samples = vec![];
    for size in [16, 64, 256] {
        let parameters = ["T".to_string()];
        let use_t = Field::App("Inner", vec![Field::Name("T")]);
        let fields = vec![use_t.clone(); size];
        let names: Vec<_> = (0..size).map(|i| format!("Extra{i:03}")).collect();
        let inners = [Field::Name("T")];
        let mut inputs = vec![
            DatatypeDeclaration {
                name: "Outer",
                parameters: &parameters,
                variants: Some(vec![("Wide", &fields)]),
            },
            DatatypeDeclaration {
                name: "Inner",
                parameters: &parameters,
                variants: Some(vec![("Item", &inners)]),
            },
        ];
        for name in &names {
            inputs.push(DatatypeDeclaration {
                name,
                parameters: &parameters,
                variants: Some(vec![("Other", &inners)]),
            });
        }
        let (environment, compiled) =
            measure_deterministic_work(|| DatatypeDeclarations::new(inputs).unwrap());
        let declaration = &environment.declarations["Outer"];
        let (values, substitution) =
            measure_deterministic_work(|| declaration.substitute(&[Value::Integer]).unwrap());
        assert_eq!(values.len(), 2);
        let (output, wide) = measure_deterministic_work(|| {
            environment
                .instantiate("Outer", &[Value::Integer])
                .unwrap()
                .unwrap()
        });
        assert_eq!(output.variants()[0].fields.len(), size);
        assert!(
            output.variants()[0]
                .fields
                .iter()
                .all(|field| field == &values[1])
        );
        let (_, lookup) = measure_deterministic_work(|| {
            environment
                .instantiate("Inner", &[Value::Integer])
                .unwrap()
                .unwrap()
        });
        assert!(compiled >= size && wide >= size && substitution > 0 && lookup > 0);
        samples.push((compiled, wide, substitution, lookup));
    }
    assert!(
        samples.windows(2).all(|pair| {
            let [a, b] = pair else { unreachable!() };
            b.0 <= 5 * a.0 && b.1 <= 5 * a.1 && a.2 == b.2 && a.3 == b.3
        }),
        "{samples:?}"
    );
}
