pub fn window<T>(v: &Vec<T>, start: usize, width: usize, skip: usize) -> &[T] {
    let (_, tail) = v.split_at(start);
    let (span, _) = tail.split_at(width);
    span.split_at(skip).1
}

pub fn window_mut<T>(v: &mut Vec<T>, start: usize, width: usize, skip: usize) -> &mut [T] {
    let (_, tail) = v.split_at_mut(start);
    let (span, _) = tail.split_at_mut(width);
    span.split_at_mut(skip).1
}

pub fn pair<T>(v: &Vec<T>, start: usize, cut: usize) -> (&[T], &[T]) {
    v.split_at(start).1.split_at(cut)
}

pub fn pair_mut<T>(v: &mut Vec<T>, start: usize, cut: usize) -> (&mut [T], &mut [T]) {
    v.split_at_mut(start).1.split_at_mut(cut)
}

pub fn present<T>(v: &Vec<Option<Box<T>>>, start: usize, width: usize, skip: usize) -> bool {
    let span = window(v, start, width, skip);
    matches!(&span[0], Some(_))
}

pub fn take<T>(
    v: &mut Vec<Option<Box<T>>>,
    start: usize,
    width: usize,
    skip: usize,
) -> Option<Box<T>> {
    let span = window_mut(v, start, width, skip);
    let slot = &mut span[0];
    slot.take()
}
