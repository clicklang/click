pub struct Log { entries: Vec<u32> }
pub fn count(x: u32) -> usize { let mut log = Log { entries: Vec::new() }; log.entries.push(x); log.entries.len() }
