use std::collections::VecDeque;

pub enum Cleanup<T> {
    Ready(T),
    Pending,
}

impl<T> Drop for Cleanup<T> {
    fn drop(&mut self) {
        if let Self::Pending = self {
            panic!("pending cleanup");
        }
    }
}

pub enum Payload<T> {
    Empty,
    Items(Vec<Option<Cleanup<T>>>),
}

// Both fields delegate to the same consuming Cleanup contract.
pub struct Queue<T> {
    head: Cleanup<T>,
    tail: Payload<T>,
}

pub fn queue<T>(head: Cleanup<T>, tail: Payload<T>) {
    let _queue = Queue { head, tail };
}

pub struct Batch<T> {
    pub contents: Payload<T>,
    pub state: u32,
}

impl<U> Drop for Batch<U> {
    fn drop(&mut self) {
        if self.state != 0 {
            panic!("batch is open");
        }
    }
}

pub fn finish<T>(contents: Payload<T>, state: u32) {
    let _batch = Batch { contents, state };
}

pub fn discard<V>(contents: Payload<V>) {
    drop(Batch { contents, state: 0 });
}

pub fn concrete(contents: Payload<Box<u32>>) {
    drop(Batch { contents, state: 0 });
}

// Rust drops the updated slot after this method returns.
pub struct Drain {
    pub slot: Option<Box<u32>>,
}

impl Drop for Drain {
    fn drop(&mut self) {
        self.slot = None;
    }
}

pub fn clear(slot: Option<Box<u32>>) {
    let _d = Drain { slot };
}

pub fn boxed(d: Box<Drain>) {
    drop(d);
}

pub struct Log {
    values: Vec<u32>,
    entries: Option<Result<u32, VecDeque<u32>>>,
}

impl Drop for Log {
    fn drop(&mut self) {}
}

pub fn wrapped(values: Vec<u32>, v: Option<Result<u32, VecDeque<u32>>>) {
    let _log = Log { values, entries: v };
}

// Only K is stored inline. The vector owns the values of V.
pub enum Bucket<K, V> {
    Missing(K),
    Items(Vec<V>),
}

pub struct Archive {
    bucket: Bucket<u32, Box<u32>>,
}

pub fn archive(bucket: Bucket<u32, Box<u32>>) {
    let _a = Archive { bucket };
}

// With the arguments reversed the box itself is inline.
pub struct Inline {
    bucket: Bucket<Box<u32>, u32>,
}

pub fn inline(bucket: Bucket<Box<u32>, u32>) {
    let _a = Inline { bucket };
}

// The Copy bound leaves just the method, even with a renamed binder.
pub struct Guard<T: Copy> {
    key: T,
    state: u32,
}

impl<A: Copy> Drop for Guard<A> {
    fn drop(&mut self) {
        if self.state != 0 {
            panic!("still open");
        }
    }
}

pub fn guard<U: Copy>(key: U, state: u32) -> U {
    let _guard = Guard { key, state };
    key
}

// Dropping the first field must keep the second field addressable.
pub struct Pair<T> {
    first: Cleanup<T>,
    next: Box<u32>,
}

impl<T> Drop for Pair<T> {
    fn drop(&mut self) {
        *self.next = 0;
    }
}

pub fn finish_pair<T>(first: Cleanup<T>, next: Box<u32>) {
    let _pair = Pair { first, next };
}
