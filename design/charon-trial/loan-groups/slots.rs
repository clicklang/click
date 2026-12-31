pub enum Slot<R> {
    Missing,
    Plain(R),
    Indexed(usize, R),
}

pub fn choose<T>(v: &Vec<T>, i: usize, plain: bool) -> Slot<&T> {
    match v.get(i) {
        None => Slot::Missing,
        Some(p) => {
            if plain {
                Slot::Plain(p)
            } else {
                Slot::Indexed(i, p)
            }
        }
    }
}

pub fn choose_mut<T>(v: &mut Vec<T>, i: usize, plain: bool) -> Slot<&mut T> {
    match v.get_mut(i) {
        None => Slot::Missing,
        Some(p) => {
            if plain {
                Slot::Plain(p)
            } else {
                Slot::Indexed(i, p)
            }
        }
    }
}

pub fn occupied<T>(v: &Vec<Option<Box<T>>>, i: usize, plain: bool) -> bool {
    match choose(v, i, plain) {
        Slot::Missing => false,
        Slot::Plain(slot) => match slot {
            Some(_) => true,
            None => false,
        },
        Slot::Indexed(_, slot) => match slot {
            Some(_) => true,
            None => false,
        },
    }
}

pub fn take<T>(v: &mut Vec<Option<Box<T>>>, i: usize, plain: bool) -> Option<Box<T>> {
    match choose_mut(v, i, plain) {
        Slot::Missing => None,
        Slot::Plain(slot) => slot.take(),
        Slot::Indexed(_, slot) => slot.take(),
    }
}

pub fn count<T>(v: &Vec<Option<Box<T>>>, i: usize, plain: bool) -> usize {
    let _item = choose(v, i, plain);
    v.len()
}

// Both outer variants contain the same tagged borrow. Its inner tag
// stays unknown until a caller chooses to inspect it.
pub fn nested_mut<T>(
    v: &mut Vec<T>,
    i: usize,
    plain: bool,
    left: bool,
) -> Result<Slot<&mut T>, Slot<&mut T>> {
    let slot = choose_mut(v, i, plain);
    if left {
        Ok(slot)
    } else {
        Err(slot)
    }
}

pub fn count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, plain: bool, left: bool) -> usize {
    let _item = nested_mut(v, i, plain, left);
    v.len()
}

// Only the selected index must be in bounds. Both alternatives carry a borrow.
pub fn either_mut<T>(v: &mut Vec<T>, i: usize, j: usize, left: bool) -> Result<&mut T, &mut T> {
    if left {
        match v.get_mut(i) {
            Some(p) => Ok(p),
            None => panic!(),
        }
    } else {
        match v.get_mut(j) {
            Some(p) => Err(p),
            None => panic!(),
        }
    }
}

pub fn count_either_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> usize {
    let _item = either_mut(v, i, j, left);
    v.len()
}

// Both paths return a bare reference. Only the selected index must be in bounds.
pub fn lookup<T>(v: &Vec<T>, i: usize, j: usize, left: bool) -> Result<&T, &T> {
    if left {
        Ok(&v[i])
    } else {
        Err(&v[j])
    }
}

pub fn present<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> bool {
    match lookup(v, i, j, left) {
        Ok(slot) => match slot {
            Some(_) => true,
            None => false,
        },
        Err(slot) => match slot {
            Some(_) => true,
            None => false,
        },
    }
}

pub fn lookup_mut<T>(v: &mut Vec<T>, i: usize, j: usize, left: bool) -> Result<&mut T, &mut T> {
    if left {
        Ok(&mut v[i])
    } else {
        Err(&mut v[j])
    }
}

pub fn take_selected<T>(
    v: &mut Vec<Option<Box<T>>>,
    i: usize,
    j: usize,
    left: bool,
) -> Option<Box<T>> {
    match lookup_mut(v, i, j, left) {
        Ok(slot) => slot.take(),
        Err(slot) => slot.take(),
    }
}

pub enum Located<R> {
    Direct(R),
    Reported(usize, Result<R, R>),
}

pub fn label_mut<T>(v: &mut Vec<T>, i: usize, tagged: bool, left: bool) -> Located<&mut T> {
    let p = &mut v[i];
    if tagged {
        if left {
            Located::Reported(i, Ok(p))
        } else {
            Located::Reported(i, Err(p))
        }
    } else {
        Located::Direct(p)
    }
}

pub fn drop_label_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, tagged: bool, left: bool) -> usize {
    let _item = label_mut(v, i, tagged, left);
    v.len()
}

// The caller need not inspect either tag to expire the selected index.
pub fn pick_mut<T>(
    v: &mut Vec<T>,
    i: usize,
    j: usize,
    left: bool,
) -> Result<Option<&mut T>, Option<&mut T>> {
    if left {
        Ok(v.get_mut(i))
    } else {
        Err(v.get_mut(j))
    }
}

pub fn measure_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> usize {
    let _borrowed = pick_mut(v, i, j, left);
    v.len()
}

// The two reads may select the same slot.
pub fn pair<T>(v: &Vec<T>, i: usize, j: usize) -> (&T, usize, &T) {
    (&v[i], i, &v[j])
}

pub fn both<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize) -> bool {
    let (x, _, y) = pair(v, i, j);
    match x {
        Some(_) => matches!(y, Some(_)),
        None => false,
    }
}

pub fn repeat<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    both(v, i, i)
}

// The two returned loans have independent tags and one shared input view.
pub fn tagged_pair<T>(v: &Vec<T>, i: usize, j: usize, plain: bool) -> (Slot<&T>, Slot<&T>) {
    (choose(v, i, plain), choose(v, j, plain))
}

pub fn count_pair<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize, plain: bool) -> usize {
    let (_a, _b) = tagged_pair(v, i, j, plain);
    v.len()
}

// A permutation of the same split, with an ordinary field between its halves.
pub fn halves_mut<T>(v: &mut Vec<T>, mid: usize) -> (&mut [T], usize, &mut [T]) {
    let (left, right) = v.split_at_mut(mid);
    (right, mid, left)
}

pub fn take_start<T>(v: &mut Vec<Option<Box<T>>>, mid: usize) -> Option<Box<T>> {
    let (right, _, _) = halves_mut(v, mid);
    let first = &mut right[0];
    first.take()
}

// An element from one half and the other half itself, in reverse order.
pub fn mix_mut<T>(v: &mut Vec<T>, mid: usize, j: usize) -> (&mut T, &mut [T]) {
    let (left, right) = v.split_at_mut(mid);
    (&mut right[j], left)
}

pub fn consume<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, j: usize) -> Option<Box<T>> {
    let (slot, _) = mix_mut(v, mid, j);
    slot.take()
}

pub fn across<T>(v: &Vec<T>, mid: usize, i: usize, j: usize) -> (&T, &T) {
    let (left, right) = v.split_at(mid);
    (&left[i], &right[j])
}

pub fn inspect_across<T>(v: &Vec<Option<Box<T>>>, mid: usize, i: usize, j: usize) -> bool {
    let (x, y) = across(v, mid, i, j);
    match x {
        Some(_) => matches!(y, Some(_)),
        None => false,
    }
}

pub fn across_mut<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) -> (&mut T, &mut T) {
    let (left, right) = v.split_at_mut(mid);
    (&mut left[i], &mut right[j])
}

// Reorder the parameters at a second generic boundary.
pub fn again_mut<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) -> (&mut T, &mut T) {
    across_mut(v, mid, j, i)
}

pub fn exchange<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, i: usize, j: usize) {
    let (x, y) = again_mut(v, mid, j, i);
    std::mem::swap(x, y);
}
