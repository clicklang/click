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

pub enum Parcel<T> {
    Item(Cleanup<T>),
    Empty,
}

pub fn optional<T>(a: Option<Cleanup<T>>) {
    let _ = a;
}

pub fn parcel<U>(x: Cleanup<U>) {
    drop(Parcel::Item(x));
}

pub fn batch<U>(a: Vec<Cleanup<U>>) {
    drop(a);
}

pub fn wrapped(a: Vec<Cleanup<u32>>) {
    drop(Some(a));
}

pub fn singleton<T>(x: Cleanup<T>) {
    let mut a = Vec::new();
    a.push(x);
    drop(a);
}

pub fn recover<T>(x: Cleanup<T>) -> Option<Cleanup<T>> {
    let mut a = Vec::new();
    a.push(x);
    a.pop()
}
