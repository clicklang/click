pub fn split_header(s: &str) -> (&str, &str) {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b':' {
            return (&s[..i], &s[i + 1..]);
        }
        i += 1;
    }
    (s, "")
}
