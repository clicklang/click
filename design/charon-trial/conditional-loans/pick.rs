pub fn pick<T>(v: &mut Vec<T>, front: bool) -> Option<&mut T> {
    if front { v.first_mut() } else { v.last_mut() }
}

pub fn choose<'a, T>(a: &'a mut Vec<T>, b: &'a mut Vec<T>, left: bool) -> Option<&'a mut T> {
    if left { a.first_mut() } else { b.last_mut() }
}

pub fn read<T>(v: &Vec<T>, front: bool) -> Option<&T> {
    if front { v.first() } else { v.last() }
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, front: bool) -> Option<Box<T>> {
    match pick(v, front) {
        Some(slot) => slot.take(),
        None => None,
    }
}

pub fn take_from<T>(
    a: &mut Vec<Option<Box<T>>>,
    b: &mut Vec<Option<Box<T>>>,
    left: bool,
) -> Option<Box<T>> {
    match choose(a, b, left) {
        Some(slot) => slot.take(),
        None => None,
    }
}
