pub fn bump(mut v: Vec<Box<u32>>) -> Vec<Box<u32>> {
    let o = v.pop();
    drop(v);
    let mut b = o.unwrap();
    *b = 7;
    let mut w: Vec<Box<u32>> = Vec::new();
    w.push(b);
    w
}

pub fn go() -> u32 {
    let mut v: Vec<Box<u32>> = Vec::new();
    v.push(Box::new(5));
    let mut w = bump(v);
    let b = w.pop().unwrap();
    *b
}

pub fn plain() -> u32 {
    let mut v: Vec<Box<u32>> = Vec::new();
    v.push(Box::new(5));
    let b = v.pop().unwrap();
    *b
}

pub fn beside(v: Vec<u32>, d: &[u32], i: usize) -> u32 {
    drop(v);
    d[i]
}

pub fn inner(d: &[u32]) -> u32 {
    {
        let mut v: Vec<u32> = Vec::new();
        v.push(1);
    }
    d[0]
}

pub fn wide(v: Vec<u32>, d: &[u64], i: usize) -> u64 {
    drop(v);
    d[i]
}

pub fn array(v: Vec<u32>, d: &[u32; 4], i: usize) -> u32 {
    drop(v);
    d[i]
}

pub fn maybe(d: &u32, x: Option<Vec<u32>>) -> u32 {
    drop(x);
    *d
}

pub fn either<T>(d: &u32, x: Option<T>) -> u32 {
    drop(x);
    *d
}

pub fn arm<T>(d: &[u32], x: Option<T>) -> u32 {
    drop(x);
    d[1]
}

pub fn popped(d: &[u64], i: usize, v: Vec<u32>) -> u64 {
    let mut w = v;
    w.pop();
    d[i]
}

pub fn boxed<T>(a: T, x: T) -> T {
    let b = Box::new(x);
    {
        let _a = a;
    }
    *b
}

pub fn poke(x: &mut Option<Box<u32>>) {
    if let Some(b) = x {
        **b = 7;
    }
}

pub fn set(v: &mut Vec<Option<Box<u32>>>) {
    let mut it = v.iter_mut();
    if let Some(x) = it.next() {
        poke(x);
    }
}

pub fn visited() -> u32 {
    let mut v: Vec<Option<Box<u32>>> = Vec::new();
    v.push(Some(Box::new(5)));
    set(&mut v);
    let b = v.pop().unwrap().unwrap();
    *b
}
