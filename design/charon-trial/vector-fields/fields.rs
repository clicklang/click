pub struct Log {
    entries: Vec<u32>,
}

/// A vector in a field of a local struct.
pub fn count(x: u32) -> usize {
    let mut log = Log {
        entries: Vec::new(),
    };
    log.entries.push(x);
    log.entries.len()
}

/// A vector in a field of a struct passed by value.
pub fn len(log: Log) -> usize {
    log.entries.len()
}
