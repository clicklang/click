pub fn set_first(x: &mut [u8], value: u8) {
    x[0] = value;
}

pub fn write_halves(bytes: &mut [u8], mid: usize) {
    let (left, right) = bytes.split_at_mut(mid);
    left[0] = 1;
    right[0] = 2;
}

pub fn lend_halves(bytes: &mut [u8], mid: usize) {
    let (left, right) = bytes.split_at_mut(mid);
    set_first(left, 3);
    set_first(right, 4);
}

pub fn lend_right_read_left(bytes: &mut [u8], mid: usize) -> u8 {
    let (left, right) = bytes.split_at_mut(mid);
    set_first(right, 4);
    left[0]
}

pub fn halves(bytes: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    bytes.split_at_mut(mid)
}
