#[derive(Clone, Copy)]
pub enum Level {
    Low,
    High,
}
#[derive(Clone, Copy)]
pub enum Wide {
    Some(u64),
    None,
}
pub struct Held {
    pub value: Wide,
    pub count: u64,
}

pub fn set(held: &mut Held, value: Wide) {
    held.value = value;
}
pub fn one(level: &mut Level, next: &mut u8) -> i32 {
    1
}
pub fn kept(level: &mut Level, other: &mut Level, value: Level) {
    *level = value;
}
#[derive(Clone, Copy)]
pub enum Large {
    Some(u64, u64, u64, u64, u64, u64, u64, u64),
    None,
}
pub struct Around {
    pub value: Large,
    pub count: u64,
}
pub fn replace(around: &mut Around, value: Large) {
    around.value = value;
}
