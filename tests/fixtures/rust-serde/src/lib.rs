#[derive(serde::Serialize, serde::Deserialize)]
pub struct Reading {
    pub value: u32,
}

pub fn read(r: &Reading) -> u32 {
    r.value
}
