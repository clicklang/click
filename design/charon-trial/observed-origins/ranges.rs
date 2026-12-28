pub fn middle<T>(v: &Vec<T>) -> &T {
    &v[v.len() / 2]
}

pub fn middle_mut<T>(v: &mut Vec<T>) -> &mut T {
    let n = v.len();
    &mut v[n / 2]
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    matches!(middle(v), Some(_))
}

pub fn take_middle<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    middle_mut(v).take()
}

pub fn tail<T>(v: &Vec<T>) -> &[T] {
    v.split_at(v.len() / 2).1
}

pub fn tail_mut<T>(v: &mut Vec<T>) -> &mut [T] {
    let mid = v.len() / 2;
    v.split_at_mut(mid).1
}

pub fn tail_occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    matches!(&tail(v)[0], Some(_))
}

pub fn take_tail<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    tail_mut(v)[0].take()
}

pub fn at_length<'a, T>(v: &'a mut Vec<T>, other: &mut Vec<u32>) -> &'a mut T {
    let i = other.len();
    other.push(0);
    &mut v[i]
}

pub fn forward<'a, T>(key: &mut Vec<u32>, items: &'a mut Vec<T>) -> &'a mut T {
    at_length(items, key)
}

pub fn take_saved<T>(v: &mut Vec<Option<Box<T>>>, other: &mut Vec<u32>) -> Option<Box<T>> {
    forward(other, v).take()
}
