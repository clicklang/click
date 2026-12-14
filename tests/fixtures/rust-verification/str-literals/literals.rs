pub fn text() -> &'static str {
    "hé\0!"
}

pub fn empty() -> &'static str {
    ""
}

pub fn size() -> usize {
    "hé\0!".len()
}

pub fn byte() -> u8 {
    let s = "hé\0!";
    s.as_bytes()[2]
}
