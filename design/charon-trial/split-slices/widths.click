verifying "widths.rs";

// `split_at` of a `&[u32]` calls the library's `slice::split_at<u32>`: the
// halves are `words[..mid]` and `words[mid..]`, as for bytes.
fn word_halves(words: &[u32], mid: usize) -> usize {
    requires mid <= words.len();
    ensures result == words.len();
}

fn word_ends(words: &[u32], mid: usize) -> u32 {
    requires 0u64 < mid;
    requires mid < words.len();
    views *words;
    ensures result == (words[0] ^ words[mid]);
}

fn word_right_first(words: &[u32], mid: usize) -> u32 {
    requires mid < words.len();
    views *words;
    ensures result == words[mid];
}

fn set_first(x: &mut [i64], value: i64) {
    requires 0u64 < x.len();
    owns *x;
    ensures x[0] == value;
}

// `split_at_mut` of a `&mut [i64]` calls `slice::split_at_mut<i64>`; the
// caller's `owns *values` covers a write through either half.
fn signed_halves(values: &mut [i64], mid: usize) -> usize {
    requires 0u64 < mid;
    requires mid < values.len();
    owns *values;
    ensures values[0] == -1i64;
    ensures values[mid] == 9i64;
    ensures result == values.len();
}

fn signed_reads(values: &mut [i64], mid: usize) -> i64 {
    requires 0u64 < mid;
    requires mid < values.len();
    requires values[0] == 5i64;
    requires values[mid] == 2i64;
    owns *values;
    ensures result == 3i64;
}

// Passing a half lends the callee that sub-range; `values[0]` survives the
// second call with no written proof.
fn lend_signed_halves(values: &mut [i64], mid: usize) {
    requires 0u64 < mid;
    requires mid < values.len();
    owns *values;
    ensures values[0] == 3i64;
    ensures values[mid] == -4i64;
}

fn signed_write_right(values: &mut [i64], mid: usize) -> usize {
    requires mid < values.len();
    owns *values;
    ensures values[mid] == 7i64;
    ensures result == values.len() - mid;
}

// A retained mutable half passes to a callee whole, lent that sub-range.
fn lend_retained_right(values: &mut [i64], mid: usize) -> i64 {
    requires 0u64 < mid;
    requires mid < values.len();
    owns *values;
    ensures values[mid] == 5i64;
    ensures result == old(values[0]);
}

fn word_pair(words: &[u32], mid: usize) -> (&[u32], &[u32]) {
    requires mid <= words.len();
    ensures result == (words[..mid], words[mid..]);
}

fn signed_pair(values: &mut [i64], mid: usize) -> (&mut [i64], &mut [i64]) {
    requires mid <= values.len();
    ensures result == (values[..mid], values[mid..]);
}
