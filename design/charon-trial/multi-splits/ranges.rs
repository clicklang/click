pub fn select<'a, T>(a: &'a Vec<T>, b: &'a Vec<T>, i: usize, j: usize) -> (&'a [T], &'a [T]) {
    (a.split_at(i).1, b.split_at(j).0)
}

pub fn select_mut<'a, T>(
    a: &'a mut Vec<T>,
    b: &'a mut Vec<T>,
    i: usize,
    j: usize,
) -> (&'a mut [T], &'a mut [T]) {
    let (left, _) = b.split_at_mut(j);
    let (_, right) = a.split_at_mut(i);
    (right, left)
}

pub fn inspect<T>(a: &Vec<Option<Box<T>>>, b: &Vec<Option<Box<T>>>, i: usize, j: usize) -> bool {
    let (x, y) = select(a, b, i, j);
    let first = &x[0];
    let second = &y[0];
    match first {
        Some(_) => matches!(second, Some(_)),
        None => false,
    }
}

pub fn exchange<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>, i: usize, j: usize) {
    let (x, y) = select_mut(a, b, i, j);
    std::mem::swap(&mut x[0], &mut y[0]);
}

pub fn at_same_cut<'a, T>(
    a: &'a mut Vec<T>,
    b: &'a mut Vec<T>,
    i: usize,
) -> (&'a mut [T], &'a mut [T]) {
    (a.split_at_mut(i).0, b.split_at_mut(i).1)
}

pub fn take_second<T>(
    a: &mut Vec<Option<Box<T>>>,
    b: &mut Vec<Option<Box<T>>>,
    i: usize,
) -> Option<Box<T>> {
    let (_, tail) = at_same_cut(a, b, i);
    let item = &mut tail[0];
    item.take()
}
