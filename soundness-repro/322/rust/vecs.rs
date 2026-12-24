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
