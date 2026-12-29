pub fn lookup<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    v.get(i)
}

pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    v.get_mut(i)
}

pub fn front<T>(v: &Vec<T>) -> Option<&T> {
    v.first()
}

pub fn back<T>(v: &Vec<T>) -> Option<&T> {
    v.last()
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    match lookup(v, i) {
        Some(slot) => match slot {
            Some(_) => true,
            None => false,
        },
        None => false,
    }
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    match lookup_mut(v, i) {
        Some(slot) => slot.take(),
        None => None,
    }
}
