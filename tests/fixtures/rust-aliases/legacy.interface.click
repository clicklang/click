fn legacy::memchr(needle: u8, haystack: &[u8]) -> Option<usize> {
    requires haystack.len() == 0u64;
    ensures result == Option<usize>::None;
}
