pub enum Batch<T, E> {
    Items(Vec<Option<Box<T>>>),
    Error(Box<E>),
}

pub fn collect<A, B>(items: Vec<Option<Box<A>>>) -> Batch<A, B> {
    Batch::Items(items)
}

pub fn unpack<T, E>(input: Batch<T, E>) -> Result<Vec<Option<Box<T>>>, Box<E>> {
    match input {
        Batch::Items(items) => Ok(items),
        Batch::Error(error) => Err(error),
    }
}

pub struct Tagged<U> {
    pub value: U,
    pub tag: u32,
}

pub enum Envelope<A, B> {
    Many(Batch<B, A>),
    Maybe(Option<Box<A>>),
    One(Result<Box<A>, Box<B>>),
    Tagged(Tagged<Box<A>>),
    Queued(Tagged<Vec<Option<Box<A>>>>),
    Empty,
}

pub fn dispose<T, E>(input: Envelope<T, E>) {
    let _ = input;
}

pub fn pack<T>(w: Tagged<T>) -> Option<Tagged<T>> {
    Some(w)
}

pub fn take<T>(input: Option<Tagged<T>>) -> Option<T> {
    match input {
        Some(w) => Some(w.value),
        None => None,
    }
}
