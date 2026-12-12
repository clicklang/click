// A method called directly on a call's slice result: rustc keeps the
// result in a compiler local the source does not name.

pub fn whole(bytes: &[u8]) -> &[u8] {
    bytes
}

pub fn whole_len(bytes: &[u8]) -> usize {
    whole(bytes).len()
}

pub fn byte_count(s: &str) -> usize {
    s.as_bytes().len()
}
