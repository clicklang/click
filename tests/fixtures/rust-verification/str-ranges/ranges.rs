pub fn split(s: &str, n: usize) -> (&str, &str) {
    s.split_at(n)
}
pub fn parts(s: &str, n: usize) -> usize {
    let (l, r) = s.split_at(n);
    l.len() + r.len()
}
pub fn middle(s: &str, i: usize, j: usize) -> &str {
    &s[i..j]
}
pub fn left(s: &str, i: usize) -> &str {
    &s[..i]
}
pub fn right(s: &str, i: usize) -> &str {
    &s[i..]
}
pub fn full(s: &str) -> &str {
    &s[..]
}
pub fn inclusive(s: &str, i: usize, j: usize) -> &str {
    &s[i..=j]
}
pub fn through(s: &str, i: usize) -> &str {
    &s[..=i]
}

pub fn guarded(s: &str, i: usize) -> &str {
    if s.is_char_boundary(i) {
        &s[..i]
    } else {
        s
    }
}

pub fn after(s: &str, offset: usize) -> &str {
    &s[offset + 1..]
}
