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

pub fn items<T>(v: &Vec<T>) -> std::slice::Iter<'_, T> {
    v.iter()
}

pub fn items_mut<T>(v: &mut Vec<T>) -> std::slice::IterMut<'_, T> {
    v.iter_mut()
}

pub fn exchange<T>(v: &mut Vec<Option<Box<T>>>) {
    let mut it = items_mut(v);
    if let Some(first) = it.next() {
        if let Some(second) = it.next() {
            drop(it);
            std::mem::swap(first, second);
        }
    }
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    let mut it = items(v);
    match it.next() {
        Some(slot) => match slot {
            Some(_) => true,
            None => false,
        },
        None => false,
    }
}

pub fn shared_one<T>(v: &Vec<Option<Box<T>>>) -> bool {
    let mut it = v.iter();
    match it.next() {
        Some(_) => match it.next() {
            Some(_) => false,
            None => true,
        },
        None => false,
    }
}

pub fn exclusive_one<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    let mut it = v.iter_mut();
    match it.next() {
        Some(_) => match it.next() {
            Some(_) => false,
            None => true,
        },
        None => false,
    }
}

pub fn shared_loop<T>(v: &Vec<Option<Box<T>>>) -> bool {
    let mut seen = false;
    for _item in v.iter() {
        seen = true;
    }
    seen
}

pub fn exclusive_loop<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    let mut seen = false;
    for _item in v.iter_mut() {
        seen = true;
    }
    seen
}
