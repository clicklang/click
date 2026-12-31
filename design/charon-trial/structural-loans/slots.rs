pub enum MaybeRef<R> {
    Missing,
    Found(usize, R),
}

pub fn rebuild<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    match v.get(i) {
        Some(p) => Some(p),
        None => None,
    }
}

pub fn rebuild_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    match v.get_mut(i) {
        Some(p) => Some(p),
        None => None,
    }
}

pub fn lookup<T>(v: &Vec<T>, i: usize) -> Result<&T, usize> {
    match v.get(i) {
        Some(p) => Ok(p),
        None => Err(i),
    }
}

pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Result<&mut T, usize> {
    match v.get_mut(i) {
        Some(p) => Ok(p),
        None => Err(i),
    }
}

pub fn find<T>(v: &Vec<T>, i: usize) -> MaybeRef<&T> {
    match lookup(v, i) {
        Ok(p) => MaybeRef::Found(i, p),
        Err(_) => MaybeRef::Missing,
    }
}

pub fn find_mut<T>(v: &mut Vec<T>, i: usize) -> MaybeRef<&mut T> {
    match lookup_mut(v, i) {
        Ok(p) => MaybeRef::Found(i, p),
        Err(_) => MaybeRef::Missing,
    }
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    match find(v, i) {
        MaybeRef::Found(_, slot) => match slot {
            Some(_) => true,
            None => false,
        },
        MaybeRef::Missing => false,
    }
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    match find_mut(v, i) {
        MaybeRef::Found(_, slot) => slot.take(),
        MaybeRef::Missing => None,
    }
}

pub fn count<T>(v: &Vec<Option<Box<T>>>, i: usize) -> usize {
    let _slot = find(v, i);
    v.len()
}

pub fn count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
    let _slot = find_mut(v, i);
    v.len()
}
