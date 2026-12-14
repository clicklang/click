pub fn find(data: &[u8]) -> Option<usize> {
    memchr::memchr(42, data)
}
