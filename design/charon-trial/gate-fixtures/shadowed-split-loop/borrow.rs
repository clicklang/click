pub fn walk(bytes: &[u8]) -> usize {
    let (bytes, _rest) = bytes.split_at(bytes.len() - bytes.len() % 4);
    let mut i = 0usize;
    while i < bytes.len() {
        i += 1;
    }
    i
}
