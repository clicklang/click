pub fn wrapped<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    let wrapped = Some(&mut v[0]);
    if let Some(slot) = wrapped {
        slot.take()
    } else {
        None
    }
}

pub fn shared<T>(v: &Vec<Option<Box<T>>>) -> bool {
    let mut it = v.iter();
    match it.next() {
        Some(_) => true,
        None => false,
    }
}

pub fn exclusive<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    let mut it = v.iter_mut();
    match it.next() {
        Some(_) => true,
        None => false,
    }
}

pub fn exchange<T>(v: &mut Vec<Option<Box<T>>>) {
    let mut it = v.iter_mut();
    if let Some(first) = it.next() {
        if let Some(second) = it.next() {
            drop(it);
            std::mem::swap(first, second);
        }
    }
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    let mut it = v.iter();
    match it.next() {
        Some(slot) => match slot {
            Some(_) => true,
            None => false,
        },
        None => false,
    }
}
