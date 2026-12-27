pub fn halves<T>(v: &Vec<T>, mid: usize) -> (&[T], &[T]) {
    v.split_at(mid)
}

pub fn halves_mut<T>(v: &mut Vec<T>, mid: usize) -> (&mut [T], &mut [T]) {
    v.split_at_mut(mid)
}

pub fn prefix<T>(v: &Vec<T>, mid: usize) -> &[T] {
    v.split_at(mid).0
}

pub fn suffix_mut<T>(v: &mut Vec<T>, mid: usize) -> &mut [T] {
    let (_, right) = v.split_at_mut(mid);
    right
}

pub fn exchange<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, cut: usize) {
    let (_, rest) = halves_mut(v, mid);
    let (left, right) = rest.split_at_mut(cut);
    std::mem::swap(&mut left[0], &mut right[0]);
}

pub fn inspect<T>(v: &Vec<Option<Box<T>>>, mid: usize, cut: usize) -> bool {
    let (_, rest) = halves(v, mid);
    let (left, right) = rest.split_at(cut);
    let a = &left[0];
    let b = &right[0];
    match a {
        Some(_) => matches!(b, Some(_)),
        None => false,
    }
}

pub fn first_present<T>(v: &Vec<Option<Box<T>>>, mid: usize) -> bool {
    let left = prefix(v, mid);
    matches!(&left[0], Some(_))
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, mid: usize) -> Option<Box<T>> {
    let right = suffix_mut(v, mid);
    let slot = &mut right[0];
    slot.take()
}
