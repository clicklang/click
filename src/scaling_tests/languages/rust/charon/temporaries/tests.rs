// Each reborrow follows its own reference, even beside unrelated chains.
use super::*;

#[test]
fn resolving_a_receiver_visits_only_its_reborrow_chain() {
    let object = Type::Vec {
        element: Box::new(Type::U32),
    };
    let ty = Type::Reference {
        mutable: true,
        pointee: Box::new(object.clone()),
    };
    let source = MirLocalId::Compiler(0);
    let unchanged = BTreeSet::from([source.clone()]);
    for n in [16, 64, 256] {
        let names: Vec<_> = (0..=n).map(MirLocalId::Compiler).collect();
        let types = names.iter().map(|name| (name, &ty)).collect();
        let assignments = names
            .windows(2)
            .map(|pair| {
                let temp = E::Borrow {
                    place: Box::new(E::Deref {
                        reference: Box::new(E::Local {
                            name: pair[0].clone(),
                        }),
                        value_type: object.clone(),
                    }),
                    value_type: ty.clone(),
                };
                (pair[1].clone(), temp)
            })
            .collect();
        for length in [1, n] {
            let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
                super::super::resolve(
                    &MirLocalId::Compiler(length),
                    &assignments,
                    &unchanged,
                    &BTreeSet::new(),
                    &types,
                    &mut BTreeMap::new(),
                    &mut BTreeSet::new(),
                )
            });
            assert!(matches!(value, Some(E::Local { name }) if name == source));
            assert_eq!(work, length as usize + 1);
        }
    }
}
