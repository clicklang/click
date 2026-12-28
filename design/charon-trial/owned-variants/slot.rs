pub fn drop_result<T, E>(input: Result<Box<T>, Box<E>>) {
    let _ = input;
}

pub fn forward<T, E>(input: Result<T, E>) -> Result<T, E> {
    input
}

pub fn flip<T, E>(input: Result<T, E>) -> Result<E, T> {
    match input {
        Ok(value) => Err(value),
        Err(error) => Ok(error),
    }
}

pub fn into_inner<T>(input: Result<Box<T>, Box<T>>) -> Box<T> {
    match input {
        Ok(value) => value,
        Err(error) => error,
    }
}

pub fn nested<T, E>(input: Result<Option<Box<T>>, Box<E>>) -> Result<Option<Box<T>>, Box<E>> {
    forward(input)
}

pub enum Either<A, B> {
    Left(A),
    Right(B),
}

pub fn reverse<A, B>(input: Either<A, B>) -> Either<B, A> {
    match input {
        Either::Left(v) => Either::Right(v),
        Either::Right(e) => Either::Left(e),
    }
}

pub fn drop_either<T, E>(input: Either<Vec<Option<Box<T>>>, Box<E>>) {
    let _ = input;
}

pub enum Packet<A, B> {
    Empty,
    One(Box<A>),
    Pair(u32, Box<A>, Box<B>),
}

pub fn drop_packet<T, E>(input: Packet<T, E>) {
    let _ = input;
}

pub fn round_trip<T, E>(input: Result<Box<T>, Box<E>>) -> Result<Box<T>, Box<E>> {
    let mut values = Vec::new();
    values.push(input);
    values.pop().unwrap()
}

pub fn drop_nested<T, E>(input: Result<Box<T>, Option<Box<E>>>) {
    let _ = input;
}

pub fn unbox<T, E>(input: Result<Box<T>, Box<E>>) -> Result<T, E> {
    match input {
        Ok(v) => Ok(*v),
        Err(e) => Err(*e),
    }
}

pub fn box_both<T, E>(input: Result<T, E>) -> Result<Box<T>, Box<E>> {
    match input {
        Ok(v) => Ok(Box::new(v)),
        Err(e) => Err(Box::new(e)),
    }
}

pub fn swap<T, E>(left: &mut Result<Box<T>, Box<E>>, right: &mut Result<Box<T>, Box<E>>) {
    std::mem::swap(left, right);
}

pub fn is_ok<T, E>(input: &Result<Box<T>, Box<E>>) -> bool {
    matches!(input, Ok(_))
}

pub enum Word {
    Narrow(Box<u32>),
    Wide(Box<u64>),
}

pub fn drop_word(input: Word) {
    let _ = input;
}
