// Scaling tests of src/surface/bounds.rs.
use super::*;

#[test]
fn constructor_evidence_and_forwarded_slots_visit_each_position_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let file = parser::parse_file_items(
        "
        spec enum Wrap<T> { Item(T) }
        bound A<T> { predicate left(x: T); }
        bound B<T> { predicate right(x: T); }
        predicate both<T: A + B>(x: Wrap<T>) { true }
        instance<T: A + B> A<Wrap<T>> { predicate left = both; }
        instance<T: A + B> B<Wrap<T>> { predicate right = both; }
    ",
    )
    .unwrap();
    let functions = ClickFunctionEnvironment::new(&[]);
    let required = TypeBound::from(["A".into(), "B".into()]);
    let allowed = TypeBounds::from([("T".into(), required.clone())]);
    let parameter = ClickType::Parameter("T".into());
    let parameters = ["T".to_owned()];
    let forwarded = CallArguments::typed(Box::new([parameter.clone()]), vec![]);
    let mut costs = Vec::new();
    for depth in [16, 64, 256] {
        let mut ty = parameter.clone();
        for _ in 0..depth {
            ty = ClickType::Algebraic(AlgebraicTypeApplication {
                name: "Wrap".into(),
                rigid: false,
                arguments: vec![ty],
            });
        }
        let root = CallArguments::typed(Box::new([ty]), vec![]);
        let ((), cost) = instrumentation::measure_deterministic_work(|| {
            generics::check_requirements(
                &required,
                &root.types[0],
                functions.datatypes().unwrap(),
                &file.bounds,
                &allowed,
            )
            .unwrap();
            let mut graph = Dependencies::predicates(&file.bounds);
            for name in ["A::left", "B::right", "both", "root"] {
                graph.declare(name, &parameters);
            }
            for slot in ["A::left", "B::right"] {
                graph.call("both", slot, &forwarded).unwrap();
            }
            graph.call("root", "A::left", &root).unwrap();
            assert_eq!(graph.edges["root"], BTreeSet::from(["both"]));
            assert_eq!(graph.demands["root"].len(), 2);
        });
        costs.push(cost);
    }
    assert!(
        costs[0] > 0 && costs.windows(2).all(|c| c[1] <= 5 * c[0]),
        "{costs:?}"
    );
}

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
                type_parameters: Vec::new(),
                type_bounds: TypeBounds::new(),
                ty: one.clone(),
                functions: BTreeMap::new(),
                predicates: BTreeMap::new(),
                laws: BTreeMap::new(),
                sealed_after: None,
                at: InstanceSite::default(),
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
                        type_parameters: Vec::new(),
                        type_bounds: TypeBounds::new(),
                        ty,
                        functions: BTreeMap::new(),
                        predicates: BTreeMap::new(),
                        laws: BTreeMap::new(),
                        sealed_after: None,
                        at: InstanceSite::default(),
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
                            type_parameters: Vec::new(),
                            type_bounds: TypeBounds::new(),
                            ty: one.clone(),
                            functions: BTreeMap::new(),
                            predicates: BTreeMap::new(),
                            laws: BTreeMap::new(),
                            sealed_after: None,
                            at: InstanceSite::default()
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
            members.push_str(&format!("function f{i}(x: T) -> T; predicate p{i}(x: T); "));
            bindings.push_str(&format!(
                "function f{i} = identity; predicate p{i} = positive; "
            ));
        }
        let file = parser::parse(&format!(
            "bound B<T> {{ {members} }} function identity(x: int32) -> int32 {{ x }}
             predicate positive(x: int32) {{ x > 0 }}
             instance B<int32> {{ {bindings} }}"
        ))
        .unwrap();
        let functions =
            ClickFunctionEnvironment::new(file.click_function_definitions()).with_bounds(&file);
        let predicates = PredicateEnvironment::new(file.predicate_definitions());
        let definitions = SpecDefinitions::new(&predicates, &functions);
        let arguments = generics::TypeSubstitution::from([(
            "T".into(),
            ClickType::Program(InterfaceType::Int32),
        )]);
        let (_, cost) = instrumentation::measure_deterministic_work(|| {
            let member = functions.get("B::f0").unwrap();
            let actual = select_function(&functions, member, &arguments).unwrap();
            assert_eq!(actual.name(), "identity");
            assert!(functions.get("B::missing").is_none());
            let member = predicates.get("B::p0").unwrap();
            let implementation = select_predicate(definitions, member, &arguments).unwrap();
            assert_eq!(implementation.name(), "positive");
            assert!(predicates.get("B::missing").is_none());
        });
        samples.push(cost);
    }
    assert!(
        samples[0] > 0 && samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn bound_forwarding_checks_only_the_written_applications() {
    let _session = crate::kernel::VerificationSession::enter();
    let predicates = PredicateEnvironment::new(&[]);
    let mut functions = ClickFunctionEnvironment::new(&[]);
    let required = TypeBounds::from([("T".into(), TypeBound::from(["Label".into()]))]);
    let concrete = generics::TypeSubstitution::from([("T".into(), ClickType::Integer)]);
    let rigid = generics::TypeSubstitution::from([("T".into(), ClickType::Parameter("R".into()))]);
    let allowed = TypeBounds::from([("R".into(), TypeBound::from(["Label".into()]))]);
    let catalog = std::sync::Arc::make_mut(&mut functions.bounds);
    catalog
        .insert(
            "Label".into(),
            Instance {
                type_parameters: Vec::new(),
                type_bounds: TypeBounds::new(),
                ty: ClickType::Integer,
                functions: BTreeMap::new(),
                predicates: BTreeMap::new(),
                laws: BTreeMap::from([("same".into(), "proof".into())]),
                sealed_after: Some(1),
                at: InstanceSite::default(),
            },
        )
        .unwrap();
    catalog.proof_order.insert("proof".into(), 1);
    catalog.proof_order.insert("client".into(), 2);
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let catalog = std::sync::Arc::make_mut(&mut functions.bounds);
        for i in catalog.instances.len() - 1..size {
            let name = format!("unrelated_{i}");
            catalog.proof_order.insert(name.clone(), i + 3);
            let other = catalog.instances["Label"].clone();
            catalog.instances.insert(name, other);
        }
        let context = SpecDefinitions {
            proving: Some("client"),
            type_bounds: &allowed,
            ..SpecDefinitions::without_structs(&predicates, &functions)
        };
        let run = |count| {
            instrumentation::measure_deterministic_work(|| {
                for _ in 0..count {
                    context.check_type_arguments(&required, &rigid).unwrap();
                    check_proofs(context, &required, &rigid).unwrap();
                    context.check_type_arguments(&required, &concrete).unwrap();
                    check_proofs(context, &required, &concrete).unwrap();
                    let cycle = SpecDefinitions {
                        proving: Some("proof"),
                        ..context
                    };
                    assert!(check_proofs(cycle, &required, &concrete).is_err());
                }
            })
            .1
        };
        let unit = run(1);
        assert_eq!(run(size), size * unit);
        samples.push(unit);
    }
    assert!(
        samples[0] > 0 && samples.windows(2).all(|p| p[0] == p[1]),
        "{samples:?}"
    );
}

#[test]
fn resource_requirements_check_only_the_written_uses() {
    use std::fmt::Write;
    let _session = crate::kernel::VerificationSession::enter();
    let functions = ClickFunctionEnvironment::new(&[]);
    let datatypes = functions.datatypes().unwrap();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut source = String::from(
            "bound Label<T> {} bound Child<T> extends Label<T> {}
             instance Label<int32> {} instance Child<int32> {}
             abstract resource leaf<X: Label>();
             resource parent<K: Child>() { owns leaf<K>(); }
             contract void Use() { owns parent<int32>(); }",
        );
        for i in 0..size {
            write!(
                source,
                "bound Tag{i}<X> {{}} abstract resource other{i}<X: Tag{i}>();"
            )
            .unwrap();
        }
        let mut file = parser::parse(&source).unwrap();
        assert_eq!(file.bounds.resources.uses.len(), 2);
        let (_, hits) = instrumentation::measure_deterministic_work(|| {
            check_parents(&file, &file, datatypes).unwrap();
        });
        let catalog = std::sync::Arc::make_mut(&mut file.bounds);
        catalog.resources.uses.last_mut().unwrap().argument = ClickType::Integer;
        let (error, miss) = instrumentation::measure_deterministic_work(|| {
            check_parents(&file, &file, datatypes).unwrap_err()
        });
        assert!(error.message().contains("no instance"), "{error}");
        samples.push((hits, miss));
    }
    assert!(
        samples[0].0 > 0 && samples[0].1 > 0 && samples.windows(2).all(|w| w[0] == w[1]),
        "{samples:?}"
    );
}
