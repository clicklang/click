pub fn find(data: &[u8]) -> Option<usize> {
    match legacy::memchr(42, data) {
        Some(i) => Some(i),
        None => modern::memchr(42, data),
    }
}
