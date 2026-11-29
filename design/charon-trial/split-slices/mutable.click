import click::separation;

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

// Passing a half lends the callee that sub-range of the caller's `owns`.
// The right half's address is the split's result, so the proof shows the
// second call's footprint, inside `bytes[mid..]`, misses `bytes[0]`.
fn lend_halves(bytes: &mut [u8], mid: usize) {
    requires 0u64 < mid;
    requires mid < bytes.len();
    owns *bytes;
    ensures bytes[0] == 3;
    ensures bytes[mid] == 4;
} by {
    step_until(statement(2).call(set_first, 0).entry);
    mark before_right;
    apply(separation::separate_adjacent_ranges(bytes.as_ptr(), 0u64, mid, bytes.len()));
    apply(separation::contains_rebase(bytes.as_ptr(), mid, bytes.len()));
    apply(separation::contains_element(bytes.as_ptr(), 0u64, mid, 0u64));
    apply(separation::separate_restrict(
        memory(bytes.as_ptr()[0u64..mid]),
        memory(bytes.as_ptr()[mid..bytes.len()]),
        memory(bytes.as_ptr()[0u64]),
        memory((bytes.as_ptr() + mid)[0u64..bytes.len() - mid])
    ));
    step();
    have contains(
        memory((bytes.as_ptr() + mid)[0u64..bytes.len() - mid]),
        statement(2).call(set_first, 0).footprint
    ) by { close(); }
    apply(separation::contains_refl(memory(bytes.as_ptr()[0u64])));
    apply(separation::separate_restrict(
        memory(bytes.as_ptr()[0u64]),
        memory((bytes.as_ptr() + mid)[0u64..bytes.len() - mid]),
        memory(bytes.as_ptr()[0u64]),
        statement(2).call(set_first, 0).footprint
    ));
    have bytes[0] == at(before_right, bytes[0]) by {
        preserve(memory(bytes.as_ptr()[0u64]), statement(2).call(set_first, 0));
    }
    step_until(function.exit);
    close();
}

fn halves(bytes: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    requires mid <= bytes.len();
    ensures result == (bytes[..mid], bytes[mid..]);
}
