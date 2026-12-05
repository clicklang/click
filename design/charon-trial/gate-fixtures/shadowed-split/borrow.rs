pub fn head(bytes: &[u8]) -> usize {
    let (bytes, _rest) = bytes.split_at(2);
    bytes.len()
}
