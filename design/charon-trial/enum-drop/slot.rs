pub enum Cleanup<T> {
    Value(Box<T>),
    Counter(Box<u32>),
    Pending,
}

impl<T> Drop for Cleanup<T> {
    fn drop(&mut self) {
        match self {
            Self::Value(_) => (),
            Self::Counter(n) => **n = 0,
            Self::Pending => panic!("pending cleanup"),
        }
    }
}

pub fn dispose<T>(a: Cleanup<T>) {
    let _ = a;
}

pub fn explicit(a: Cleanup<u32>) {
    drop(a);
}

pub fn constructed<T>(x: Box<T>) {
    drop(Cleanup::Value(x));
}
