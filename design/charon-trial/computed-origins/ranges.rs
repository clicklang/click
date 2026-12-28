pub fn next<T>(v: &Vec<T>, i: usize) -> &T {
    &v[i + 1]
}

pub fn next_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    &mut v[i + 1]
}

pub fn after_mut<T>(skip: usize, v: &mut Vec<T>, start: usize) -> &mut T {
    let i = start + skip;
    next_mut(v, i)
}

pub fn take_after<T>(v: &mut Vec<Option<Box<T>>>, start: usize, skip: usize) -> Option<Box<T>> {
    after_mut(skip, v, start).take()
}

pub fn snapshot(v: &mut Vec<u32>, mut i: usize, j: usize, x: u32) -> u32 {
    let item = next_mut(v, i);
    i = j;
    *item = x;
    *next(v, i)
}

pub fn shifted<T>(v: &Vec<T>, n: usize) -> &[T] {
    v.split_at(n + 1).1
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, n: usize) -> bool {
    matches!(&shifted(v, n)[0], Some(_))
}

pub fn middle_mut<T>(v: &mut Vec<T>, lo: usize, hi: usize) -> &mut [T] {
    let mid = lo + (hi - lo) / 2;
    v.split_at_mut(mid).1
}

pub fn take_middle<T>(v: &mut Vec<Option<Box<T>>>, lo: usize, hi: usize) -> Option<Box<T>> {
    middle_mut(v, lo, hi)[0].take()
}

pub fn mixed<'a, T>(a: &'a mut Vec<T>, b: &'a mut Vec<T>, n: usize) -> (&'a mut [T], &'a mut [T]) {
    (a.split_at_mut(n).0, b.split_at_mut(n + 1).1)
}

pub fn take_second<T>(
    a: &mut Vec<Option<Box<T>>>,
    b: &mut Vec<Option<Box<T>>>,
    n: usize,
) -> Option<Box<T>> {
    let (_, tail) = mixed(a, b, n);
    tail[0].take()
}

pub fn lookup_next<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    v.get_mut(i + 1)
}

pub fn take_if_present<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    match lookup_next(v, i) {
        Some(slot) => slot.take(),
        None => None,
    }
}

pub fn stride_mut<T>(v: &mut Vec<T>, i: usize, width: usize) -> &mut T {
    &mut v[(i * 2) % width]
}

pub fn take_stride<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    let width = v.len();
    stride_mut(v, i, width).take()
}
