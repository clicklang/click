pub fn pop<T>(v: &mut Vec<T>) -> Option<T> {
    v.pop()
}

pub fn remove<T>(v: &mut Vec<T>, i: usize) -> T {
    v.remove(i)
}

pub fn pop_slot<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Option<Box<T>>> {
    pop(v)
}

pub fn remove_slot<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    remove(v, i)
}

pub fn middle<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    let removed = v.remove(1);
    let tail = v.pop().unwrap();
    drop(removed);
    tail
}

pub fn recover<T>(x: T) -> T {
    let mut v = Vec::new();
    v.push(Some(Box::new(x)));
    v.push(None);
    let b = v.remove(0).unwrap();
    drop(v);
    *b
}
