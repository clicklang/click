verifying "retained.rs";

// A retained pair's halves are its fields: `pair.0` is `bytes[..mid]` and
// `pair.1` is `bytes[mid..]`, read through the reborrow rustc makes of each.
fn shared_left_length(bytes: &[u8], mid: usize) -> usize {
    requires mid <= bytes.len();
    ensures result == mid;
}

fn shared_left_first(bytes: &[u8], mid: usize) -> u8 {
    requires 0u64 < mid;
    requires mid <= bytes.len();
    ensures result == bytes[0];
}

fn shared_right_first(bytes: &[u8], mid: usize) -> u8 {
    requires mid < bytes.len();
    ensures result == bytes[mid];
}

fn mutable_left_length(bytes: &mut [u8], mid: usize) -> usize {
    requires mid <= bytes.len();
    ensures result == mid;
}

fn mutable_right_length(bytes: &mut [u8], mid: usize) -> usize {
    requires mid <= bytes.len();
    ensures result == bytes.len() - mid;
}

fn mutable_left_first(bytes: &mut [u8], mid: usize) -> u8 {
    requires 0u64 < mid;
    requires mid <= bytes.len();
    owns *bytes;
    ensures result == bytes[0];
}

fn mutable_right_first(bytes: &mut [u8], mid: usize) -> u8 {
    requires mid < bytes.len();
    owns *bytes;
    ensures result == bytes[mid];
}

// A write through a retained mutable half writes the receiver's byte.
fn mutable_write_right(bytes: &mut [u8], mid: usize) {
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[mid] == 7;
}

fn set_first(x: &mut [u8], value: u8) {
    requires 0u64 < x.len();
    owns *x;
    ensures x[0] == value;
}

// Lending the retained right half to a callee leaves the left half's bytes:
// `pair.0[0]` after the call is the receiver's first byte at entry.
fn lend_retained_right(bytes: &mut [u8], mid: usize) -> u8 {
    requires 0u64 < mid;
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[mid] == 5;
    ensures result == old(bytes[0]);
}
