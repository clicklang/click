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
                functions: BTreeMap::new(),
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
                .insert(
                    "Label".into(),
                    Instance {
                        ty,
                        functions: BTreeMap::new(),
                        at: None,
                    },
                )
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
                            functions: BTreeMap::new(),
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

#[test]
fn bound_member_lookup() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut members = String::new();
        let mut bindings = String::new();
        for i in 0..size {
            members.push_str(&format!("function f{i}(x: T) -> T; "));
            bindings.push_str(&format!("function f{i} = identity; "));
        }
        let file = parser::parse(&format!(
            "bound B<T> {{ {members} }} function identity(x: int32) -> int32 {{ x }}
             instance B<int32> {{ {bindings} }}"
        ))
        .unwrap();
        let functions =
            ClickFunctionEnvironment::new(file.click_function_definitions()).with_bounds(&file);
        let arguments = generics::TypeSubstitution::from([(
            "T".into(),
            ClickType::Program(InterfaceType::Int32),
        )]);
        let (_, cost) = instrumentation::measure_deterministic_work(|| {
            let member = functions.get("B::f0").unwrap();
            let actual = select_function(&functions, member, &arguments).unwrap();
            assert_eq!(actual.name(), "identity");
            assert!(functions.get("B::missing").is_none());
        });
        samples.push(cost);
    }
    assert!(
        samples[0] > 0 && samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}
