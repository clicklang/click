pub fn boundary(s: &str, index: usize) -> bool {
    s.is_char_boundary(index)
}

pub fn byte_view(s: &str) -> &[u8] {
    s.as_bytes()
}

pub fn interior() -> bool {
    let s = "é";
    s.is_char_boundary(1)
}

pub fn end() -> bool {
    let s = "é";
    s.is_char_boundary(2)
}

pub fn past() -> bool {
    let s = "é";
    s.is_char_boundary(3)
}
