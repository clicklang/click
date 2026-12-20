// Scaling tests of src/types.rs. Building a declarator can visit each
// constructor once. Using its handle must be independent of its depth.
use crate::instrumentation::measure_deterministic_work;
use crate::languages::interface::InterfaceType;
use std::hash::{Hash, Hasher};

#[derive(Default)]
struct ByteCounter(usize);
impl Hasher for ByteCounter {
    fn write(&mut self, bytes: &[u8]) {
        self.0 += bytes.len();
    }

    fn finish(&self) -> u64 {
        self.0 as u64
    }
}

#[test]
fn type_lookup_and_projection_do_constant_work_per_parent() {
    let mut first = None;
    let node = InterfaceType::struct_type("tree");
    for depth in [8, 64, 512, 4096] {
        let (ty, build) =
            measure_deterministic_work(|| (0..depth).fold(node, |child, _| child.ptr().array(2)));
        // Each layer interns a pointer and an array, once in each table.
        assert!(build <= 4 * depth, "{build} operations at depth {depth}");

        let (kernel, lookup) = measure_deterministic_work(|| {
            let id = ty.intern();
            assert_eq!(id, ty.intern());
            let kernel = ty.to_kernel_type();
            assert_eq!(id.projection().get(), kernel);
            assert_eq!(ty.ptr().pointee(), Some(ty));
            assert_eq!(kernel.ptr().pointee(), Some(kernel));
            kernel
        });

        let mut counter = ByteCounter::default();
        ty.hash(&mut counter);
        kernel.hash(&mut counter);
        let cost = (lookup, counter.finish());
        assert!(lookup > 0 && counter.finish() > 0);
        assert_eq!(cost, *first.get_or_insert(cost), "depth {depth}");

        // Reverse conversion visits each layer once and does not recurse
        // on the host stack. The forward projection above follows one edge.
        let (roundtrip, reverse) = measure_deterministic_work(|| InterfaceType::from(kernel));
        assert_eq!(roundtrip, ty);
        assert!(
            reverse <= 4 * depth,
            "{reverse} operations at depth {depth}"
        );
    }
}
