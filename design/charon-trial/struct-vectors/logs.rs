pub struct Log {
    entries: Vec<u32>,
}

pub struct Pair {
    left: Vec<u32>,
    right: Vec<u32>,
}

pub struct Slot {
    entries: Option<Vec<u32>>,
}

pub struct Held<T> {
    value: T,
}

pub fn discard<T>(x: T) {}

pub fn wrapped(v: Vec<u32>) {
    let log = Log { entries: v };
}

pub fn dropped(log: Log) {}

pub fn discarded(log: Log) {
    discard(log);
}

pub fn boxed(v: Vec<u32>) {
    let log = Box::new(Log { entries: v });
}

pub fn replaced(a: Vec<u32>, b: Vec<u32>) -> Log {
    let mut log = Log { entries: a };
    log = Log { entries: b };
    log
}

pub fn one_arm(v: Vec<u32>, early: bool) -> u32 {
    let log = Log { entries: v };
    if early {
        drop(log);
        1
    } else {
        2
    }
}

pub fn left(pair: Pair) -> Vec<u32> {
    pair.left
}

pub fn opened(log: Log) -> Vec<u32> {
    let Log { entries } = log;
    entries
}

pub fn both(pair: Pair) {}

pub fn optional(v: Vec<u32>) {
    let slot = Slot { entries: Some(v) };
}

pub fn count(x: u32) -> usize {
    let mut log = Log {
        entries: Vec::new(),
    };
    log.entries.push(x);
    log.entries.len()
}

pub fn explicit(v: Vec<u32>) {
    let log = Log { entries: v };
    drop(log);
}

pub fn released<T>(x: T) {
    let held = Held { value: x };
    std::mem::drop(held);
}
