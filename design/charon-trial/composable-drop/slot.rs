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
    Pair(Option<Cleanup<T>>, Cleanup<u32>),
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

pub fn optional_batch<U>(a: Vec<Option<Cleanup<U>>>) {
    drop(a);
}

pub fn parcels<U>(a: Vec<Parcel<U>>) {
    drop(a);
}

pub fn occupied<T>(x: Cleanup<T>) {
    let mut a: Vec<Option<Cleanup<T>>> = Vec::new();
    a.push(Some(x));
    drop(a);
}

pub fn recover_slot<T>(x: Option<Cleanup<T>>) -> Option<Option<Cleanup<T>>> {
    let mut a: Vec<Option<Cleanup<T>>> = Vec::new();
    a.push(None);
    a.push(x);
    a.pop()
}

pub fn nested_batch<V>(a: Vec<Option<Vec<Cleanup<V>>>>) {
    drop(a);
}

pub fn groups<V>(a: Vec<Vec<Option<Vec<Cleanup<V>>>>>) {
    let _ = a;
}

pub fn packed_row<T>(x: Cleanup<T>) {
    let mut row = Vec::new();
    row.push(x);
    let mut a = Vec::new();
    a.push(Some(row));
    drop(a);
}

pub fn recover_row<T>(x: Option<Vec<Cleanup<T>>>) -> Option<Vec<Cleanup<T>>> {
    let mut a: Vec<Option<Vec<Cleanup<T>>>> = Vec::new();
    a.push(x);
    a.push(None);
    a.remove(0)
}
