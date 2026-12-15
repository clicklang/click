pub fn same(a: &str, b: &str) -> bool {
    a == b
}
pub fn different(a: &str, b: &str) -> bool {
    a != b
}
pub fn key(a: &str) -> bool {
    a == "hé"
}
pub fn nul() -> bool {
    let left = "a\0b";
    let right = "a\0c";
    left != right
}
pub fn repeated() -> bool {
    let left = "xy";
    let right = "xy";
    left == right
}
