use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn method_slots_use_one_index_on_hits_and_misses() {
    for n in [16, 64, 256] {
        let mut library = Catalog::default();
        let mut names = Vec::new();
        for index in 0..n {
            let path = key(&format!("C{index}::push"));
            let (_, header) = Declaration::read("", "C::push<T>(v: &mut C<T>, x: T) {").unwrap();
            library.declarations.insert(path.clone(), header);
            names.push((path, key(&format!("C{index}::missing"))));
        }
        let (_, work) = measure_deterministic_work(|| {
            for (present, missing) in &names {
                assert_eq!(library.declaration(present).unwrap().parameters, ["v", "x"]);
                assert!(library.declaration(missing).is_none());
            }
        });
        assert_eq!(work, 2 * n);
    }
}
