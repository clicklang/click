/// The null address is built once per thread and that build is not charged:
/// any number of calls costs no work, the first in the thread included, and
/// each returns the address a fresh build produces.
#[test]
fn null_address_is_built_once() {
    use crate::kernel::{Address, AddressOffset, VerificationSession};
    for count in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let (addresses, work) = crate::instrumentation::measure_deterministic_work(|| {
            (0..count).map(|_| Address::null()).collect::<Vec<_>>()
        });
        assert_eq!(work, 0, "{count} null addresses cost {work}");
        let fresh = Address::new("null".into(), AddressOffset::constant(0));
        assert!(addresses.iter().all(|address| *address == fresh));
        assert!(addresses.iter().all(Address::is_in_null_block));
    }
}
