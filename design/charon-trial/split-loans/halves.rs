pub fn exchange<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) {
    let (left, right) = v.split_at_mut(mid);
    std::mem::swap(&mut left[i], &mut right[j]);
}

pub fn swap_ends<T>(v: &mut Vec<Option<Box<T>>>) {
    if v.len() >= 2 {
        let last = v.len() - 1;
        let (left, right) = v.split_at_mut(last);
        std::mem::swap(&mut left[0], &mut right[0]);
    }
}

pub fn inspect<T>(v: &Vec<Option<Box<T>>>, mid: usize) -> bool {
    let (left, right) = v.split_at(mid);
    let a = &left[0];
    let b = &right[0];
    match a {
        Some(_) => matches!(b, Some(_)),
        None => false,
    }
}
