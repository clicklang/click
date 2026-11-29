verifying "mutable.rs";

fn set_first(x: &mut [u8], value: u8) {
    requires 0u64 < x.len();
    owns *x;
    ensures x[0] == value;
}

// A write through a half writes the receiver's bytes: `left[0]` is
// `bytes[0]` and `right[0]` is `bytes[mid]`, under the caller's `owns`.
fn write_halves(bytes: &mut [u8], mid: usize) {
    requires 0u64 < mid;
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[0] == 1;
    ensures bytes[mid] == 2;
}

// Passing a half lends the callee that sub-range of the caller's `owns`;
// `bytes[0]` survives the second call, whose footprint is inside
// `bytes[mid..]`, with no written proof.
fn lend_halves(bytes: &mut [u8], mid: usize) {
    requires 0u64 < mid;
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[0] == 3;
    ensures bytes[mid] == 4;
}

// The left half's byte read after lending the right half is the receiver's
// first byte at entry.
fn lend_right_read_left(bytes: &mut [u8], mid: usize) -> u8 {
    requires 0u64 < mid;
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[mid] == 4;
    ensures result == old(bytes[0]);
}

fn halves(bytes: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    requires mid <= bytes.len();
    ensures result == (bytes[..mid], bytes[mid..]);
}
