pub trait Shape {
    fn area(&self, scale: i32) -> i32;
}

pub struct Looping {
    pub side: i32,
}

impl Shape for Looping {
    fn area(&self, scale: i32) -> i32 {
        total(self, scale)
    }
}

pub fn total<S: Shape>(shape: &S, scale: i32) -> i32 {
    shape.area(scale)
}

pub trait Holder<T> {
    fn get(&self, x: T) -> i32;
}

pub struct Wrap {
    pub puts: u32,
}

impl<T: Copy> Holder<T> for Wrap {
    fn get(&self, x: T) -> i32 {
        peek(self)
    }
}

pub fn peek<H: Holder<u32>>(holder: &H) -> i32 {
    holder.get(0)
}

pub fn ping<T: Copy>(x: T, n: i32) -> i32 {
    pong::<u32>(0, n)
}

pub fn pong<T: Copy>(x: T, n: i32) -> i32 {
    ping::<u32>(0, n)
}

pub trait Level {
    fn level(&self, scale: i32) -> i32;
}

pub struct Seven {
    pub side: i32,
}

impl Level for Seven {
    fn level(&self, scale: i32) -> i32 {
        seven::<u32>(0)
    }
}

pub fn seven<T: Copy>(x: T) -> i32 {
    7
}

pub fn measure<L: Level>(level: &L, scale: i32) -> i32 {
    level.level(scale)
}

pub fn run(n: i32) -> i32 {
    let looping = Looping { side: 1 };
    let wrap = Wrap { puts: 1 };
    let last = Seven { side: 1 };
    total(&looping, n);
    peek(&wrap);
    ping::<u32>(0, n);
    measure(&last, n)
}
