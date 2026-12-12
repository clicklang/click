pub fn word_halves(words: &[u32], mid: usize) -> usize {
    let (left, right) = words.split_at(mid);
    left.len() + right.len()
}

pub fn word_ends(words: &[u32], mid: usize) -> u32 {
    let (left, right) = words.split_at(mid);
    left[0] ^ right[0]
}

pub fn word_right_first(words: &[u32], mid: usize) -> u32 {
    let pair = words.split_at(mid);
    pair.1[0]
}

pub fn set_first(x: &mut [i64], value: i64) {
    x[0] = value;
}

pub fn signed_halves(values: &mut [i64], mid: usize) -> usize {
    let (left, right) = values.split_at_mut(mid);
    left[0] = -1;
    right[0] = 9;
    left.len() + right.len()
}

pub fn signed_reads(values: &mut [i64], mid: usize) -> i64 {
    let (left, right) = values.split_at_mut(mid);
    left[0] - right[0]
}

pub fn lend_signed_halves(values: &mut [i64], mid: usize) {
    let (left, right) = values.split_at_mut(mid);
    set_first(left, 3);
    set_first(right, -4);
}

pub fn signed_write_right(values: &mut [i64], mid: usize) -> usize {
    let pair = values.split_at_mut(mid);
    pair.1[0] = 7;
    pair.1.len()
}

pub fn lend_retained_right(values: &mut [i64], mid: usize) -> i64 {
    let pair = values.split_at_mut(mid);
    set_first(pair.1, 5);
    pair.0[0]
}

pub fn word_pair(words: &[u32], mid: usize) -> (&[u32], &[u32]) {
    words.split_at(mid)
}

pub fn signed_pair(values: &mut [i64], mid: usize) -> (&mut [i64], &mut [i64]) {
    values.split_at_mut(mid)
}
