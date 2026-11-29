pub fn shared_left_length(bytes: &[u8], mid: usize) -> usize {
    let pair = bytes.split_at(mid);
    pair.0.len()
}

pub fn shared_left_first(bytes: &[u8], mid: usize) -> u8 {
    let pair = bytes.split_at(mid);
    pair.0[0]
}

pub fn shared_right_first(bytes: &[u8], mid: usize) -> u8 {
    let pair = bytes.split_at(mid);
    pair.1[0]
}

pub fn mutable_left_length(bytes: &mut [u8], mid: usize) -> usize {
    let pair = bytes.split_at_mut(mid);
    pair.0.len()
}

pub fn mutable_right_length(bytes: &mut [u8], mid: usize) -> usize {
    let pair = bytes.split_at_mut(mid);
    pair.1.len()
}

pub fn mutable_left_first(bytes: &mut [u8], mid: usize) -> u8 {
    let pair = bytes.split_at_mut(mid);
    pair.0[0]
}

pub fn mutable_right_first(bytes: &mut [u8], mid: usize) -> u8 {
    let pair = bytes.split_at_mut(mid);
    pair.1[0]
}

pub fn mutable_write_right(bytes: &mut [u8], mid: usize) {
    let pair = bytes.split_at_mut(mid);
    pair.1[0] = 7;
}
