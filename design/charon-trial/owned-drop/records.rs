pub struct Drain {
    pub slot: Option<Box<u32>>,
}

impl Drop for Drain {
    fn drop(&mut self) {
        self.slot = None;
    }
}

pub enum Work {
    Pair(Drain, Drain),
    Empty,
}

pub struct Ticket {
    pub state: u32,
}

impl Drop for Ticket {
    fn drop(&mut self) {
        if self.state != 0 {
            panic!("ticket is open");
        }
    }
}

pub struct Batch<T> {
    pub state: u32,
    pub contents: Vec<T>,
}

impl<U> Drop for Batch<U> {
    fn drop(&mut self) {
        if self.state != 0 {
            panic!("batch is open");
        }
    }
}

pub fn pass<T>(x: T) -> T {
    x
}

pub fn swap<T>(left: &mut T, right: &mut T) {
    std::mem::swap(left, right);
}

pub fn discard<T>(x: T) {
    drop(x);
}

pub fn finish(d: Drain, rows: Vec<Option<Drain>>) {
    discard(pass(d));
    discard(rows);
}

pub fn run(work: Work) {
    drop(work);
}

pub fn release(state: u32, other: u32) {
    discard(Ticket { state });
    discard(Some(Ticket { state: other }));
}

pub fn optional_ticket(slot: Option<Ticket>) {
    discard(slot);
}

pub fn relay(d: Batch<Box<u32>>) -> Batch<Box<u32>> {
    pass(d)
}

pub fn exchange<A>(a: &mut Vec<Option<Batch<A>>>, b: &mut Vec<Option<Batch<A>>>) {
    swap(a, b);
}

pub fn close(batch: Batch<Box<u32>>) {
    discard(batch);
}

pub fn clear<U>(rows: Vec<Option<Batch<U>>>) {
    discard(rows);
}

pub fn build(slot: Option<Box<u32>>) {
    let mut rows = Vec::new();
    rows.push(Some(Drain { slot }));
    discard(rows);
}

pub fn boxed_ticket(ticket: Box<Ticket>) {
    discard(ticket);
}

pub fn ticket_slots(tickets: Vec<Option<Box<Ticket>>>) {
    discard(tickets);
}

pub fn batches<T>(rows: Vec<Batch<T>>) {
    discard(rows);
}

pub fn boxed_batches<T>(rows: Vec<Box<Batch<T>>>) {
    discard(rows);
}

pub fn nested_boxes<T>(items: Vec<Box<Box<T>>>) {
    discard(items);
}

pub fn choose(a: Vec<Option<Drain>>, b: Vec<Option<Drain>>, second: bool) -> Vec<Option<Drain>> {
    let mut left = pass(a);
    let mut right = b;
    if second {
        swap(&mut left, &mut right);
    }
    discard(right);
    left
}
