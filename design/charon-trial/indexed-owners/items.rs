use std::collections::VecDeque;

pub fn pass<T>(x: T) -> T {
    x
}

pub fn relay<T>(q: VecDeque<Option<Box<T>>>) -> VecDeque<Option<Box<T>>> {
    pass(q)
}

pub fn cycle<T>(x: Option<Box<T>>) -> Option<Option<Box<T>>> {
    let mut q = VecDeque::new();
    q.push_front(x);
    q.push_back(None);
    q.pop_front()
}

pub fn back_round_trip<T>(x: T) -> Option<T> {
    let mut q = VecDeque::new();
    q.push_back(x);
    q.pop_back()
}

pub fn move_front<T>(q: &mut VecDeque<T>, v: &mut Vec<T>) {
    let x = q.pop_front().unwrap();
    v.push(x);
}

pub fn middle<T>(q: &VecDeque<T>) -> &T {
    &q[q.len() / 2]
}

pub fn middle_mut<T>(q: &mut VecDeque<T>) -> &mut T {
    let n = q.len();
    &mut q[n / 2]
}

pub fn occupied<T>(q: &VecDeque<Option<Box<T>>>) -> bool {
    matches!(middle(q), Some(_))
}

pub fn take_middle<T>(q: &mut VecDeque<Option<Box<T>>>) -> Option<Box<T>> {
    middle_mut(q).take()
}

pub enum Cleanup<T> {
    Ready(Box<T>),
    Pending,
}

impl<T> Drop for Cleanup<T> {
    fn drop(&mut self) {
        if let Self::Pending = self {
            panic!("pending cleanup");
        }
    }
}

pub fn rows<T>(q: VecDeque<Option<Vec<Cleanup<T>>>>) {
    drop(q);
}

pub fn columns<T>(v: Vec<Option<VecDeque<Cleanup<T>>>>) {
    drop(v);
}
