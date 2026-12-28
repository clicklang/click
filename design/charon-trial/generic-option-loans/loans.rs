// `constructed` lends an `Option<T>` whose size only `sizeof` names, first to a
// callee that writes it and then to one that reads it.
pub fn shrink<T: Copy>(o: &mut Option<T>) {
    *o = None;
}

pub fn peek<T: Copy>(o: &Option<T>) -> bool {
    match *o {
        Some(_) => true,
        None => false,
    }
}

pub fn constructed<T: Copy>(x: T) -> bool {
    let mut o = Some(x);
    shrink(&mut o);
    peek(&o)
}

pub fn plain<T: Copy>(x: T) -> bool {
    let o = Some(x);
    peek(&o)
}

// Each pass reads the value the pass before wrote.
pub fn repeated<T: Copy>(x: T, n: u32) -> bool {
    let mut o = Some(x);
    let mut i = n;
    while i > 0 {
        peek(&o);
        shrink(&mut o);
        i -= 1;
    }
    peek(&o)
}

pub fn at_u32(x: u32) -> bool {
    repeated(x, 2);
    constructed(x)
}
