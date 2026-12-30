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

pub fn pass<T>(x: T) -> T {
    x
}

pub fn swap<T>(left: &mut T, right: &mut T) {
    std::mem::swap(left, right);
}

pub fn discard<T>(x: T) {
    drop(x);
}

pub fn keep_first<U>(first: U, second: U) -> U {
    discard(pass(second));
    first
}

pub fn expire<A, B>(x: A, y: B) {
    let _ = x;
    let _ = y;
}

pub fn choose<A>(x: A, y: A, keep_second: bool) -> A {
    if keep_second {
        drop(x);
        y
    } else {
        drop(y);
        x
    }
}

pub fn relay<T>(v: Vec<Option<Cleanup<T>>>) -> Vec<Option<Cleanup<T>>> {
    pass(v)
}

pub fn exchange<T>(a: &mut Vec<Option<Cleanup<T>>>, b: &mut Vec<Option<Cleanup<T>>>) {
    swap(a, b);
}

pub fn clear<T>(v: Vec<Option<Cleanup<T>>>) {
    discard(v);
}

pub fn select<T>(
    a: Vec<Option<Cleanup<T>>>,
    b: Vec<Option<Cleanup<T>>>,
) -> Vec<Option<Cleanup<T>>> {
    keep_first(b, a)
}

pub fn finish<U>(x: Cleanup<U>, y: Option<Cleanup<U>>) {
    expire(x, y);
}

pub fn choose_ready<A>(a: Cleanup<A>, b: Cleanup<A>, keep_b: bool) -> Cleanup<A> {
    choose(a, b, keep_b)
}

pub struct Wrapper<A> {
    pub field: A,
}

pub fn clear_wrapper<T>(v: Wrapper<Cleanup<T>>) {
    discard(v);
}
