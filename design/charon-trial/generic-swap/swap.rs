pub fn swap<T>(left: &mut T, right: &mut T) {
    std::mem::swap(left, right);
}

pub fn options<T>(left: &mut Option<Box<T>>, right: &mut Option<Box<T>>) {
    core::mem::swap(left, right);
}

pub fn twice<T>(left: &mut T, right: &mut T) {
    swap(left, right);
    swap(right, left);
}

pub fn word(left: &mut u32, right: &mut u32) {
    swap(left, right);
}

pub fn transfer<T>(value: Option<Box<T>>) -> Option<Box<T>> {
    let mut left = value;
    let mut right = None;
    swap(&mut left, &mut right);
    right
}

pub fn boxes<T>(a: Box<T>, b: Box<T>) -> Box<T> {
    let mut left = a;
    let mut right = b;
    swap(&mut left, &mut right);
    left
}

pub fn vectors<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>) {
    std::mem::swap(a, b);
}
