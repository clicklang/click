use super::prefix_length;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn literal_witness_reads_exactly_through_the_first_marker() {
    for size in [1, 8, 64, 512] {
        let mut bytes = vec![b'a'; size];
        let scan = |bytes: &[u8]| measure_deterministic_work(|| prefix_length(bytes, 0));
        assert_eq!(scan(&bytes), (None, size));
        bytes.extend([0, b'b', 0]);
        assert_eq!(scan(&bytes), (Some(size), size + 1));
        bytes[0] = 0;
        assert_eq!(scan(&bytes), (Some(0), 1));
        assert_eq!(scan(&bytes[size..]), (Some(0), 1));
    }
}
