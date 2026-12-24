// Scaling tests of src/surface/bounds.rs.
use super::*;

#[test]
fn bound_lookup_and_forwarding() {
    let _session = crate::kernel::VerificationSession::enter();
    let functions = ClickFunctionEnvironment::new(&[]);
    let datatypes = functions.datatypes().unwrap();
    let mut catalog = Catalog::default();
    let mut allowed = TypeBounds::new();
    let required = TypeBound::from(["Label".to_owned()]);
    let one = ClickType::Integer;
    let rigid = ClickType::Parameter("T".to_owned());
    let mut results = Vec::new();
    catalog
        .insert(
            "Label".into(),
            Instance {
                ty: one.clone(),
                at: None,
            },
        )
        .unwrap();
    allowed.insert("T".to_string(), required.clone());
    for size in [16, 64, 256] {
        for i in 0..size {
            let key = format!("N{size}_{i}");
            let ty = ClickType::Algebraic(AlgebraicTypeApplication::concrete(&key));
            catalog
                .insert("Label".into(), Instance { ty, at: None })
                .unwrap();
            allowed.get_mut("T").unwrap().insert(key);
        }
        let ((), cost) = instrumentation::measure_deterministic_work(|| {
            assert!(catalog.instance("Label", &one).is_ok());
            assert!(
                catalog
                    .instance("Label", &ClickType::Program(InterfaceType::UInt8))
                    .is_err()
            );
            assert!(
                catalog
                    .insert(
                        "Label".into(),
                        Instance {
                            ty: one.clone(),
                            at: None
                        }
                    )
                    .is_err()
            );
            generics::check_requirements(&required, &rigid, datatypes, &catalog, &allowed).unwrap();
        });
        results.push(cost);
    }
    assert!(
        results[0] > 0 && results.windows(2).all(|pair| pair[0] == pair[1]),
        "{results:?}"
    );
}
