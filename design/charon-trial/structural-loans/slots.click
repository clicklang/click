import click::rust::vec;
verifying "slots.rs";

// Reconstruct both variants instead of forwarding the value directly.
fn slots::rebuild<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < vec::len(old(*v));
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => { step_until(function.exit); },
    }
}

fn slots::rebuild_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < vec::len(old(*v));
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => { step_until(function.exit); },
    }
}

// A miss has data, but no reference.
fn slots::lookup<T>(v: &Vec<T>, i: usize) -> Result<&T, usize> {
    ensures (match result { Result::Ok(p) => false, Result::Err(n) => true }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Result::Ok(p) => true, Result::Err(n) => false }) implies
        i < vec::len(old(*v));
    ensures (match result { Result::Ok(p) => i, Result::Err(n) => n }) == i;
    ensures (match result {
        Result::Ok(p) => *p,
        Result::Err(n) => vec::get(old(*v), i),
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => { step_until(function.exit); },
    }
}

fn slots::lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Result<&mut T, usize> {
    ensures *v == old(*v);
    ensures (match result { Result::Ok(p) => false, Result::Err(n) => true }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Result::Ok(p) => true, Result::Err(n) => false }) implies
        i < vec::len(old(*v));
    ensures (match result { Result::Ok(p) => i, Result::Err(n) => n }) == i;
    ensures (match result {
        Result::Ok(p) => *p,
        Result::Err(n) => vec::get(old(*v), i),
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => { step_until(function.exit); },
    }
}

// The reference is in the second field of the second variant.
fn slots::find<T>(v: &Vec<T>, i: usize) -> slots::MaybeRef<&T> {
    ensures (match result { slots::MaybeRef::Missing => true, slots::MaybeRef::Found(n, p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { slots::MaybeRef::Missing => false, slots::MaybeRef::Found(n, p) => true }) implies
        i < vec::len(old(*v));
    ensures (match result { slots::MaybeRef::Missing => i, slots::MaybeRef::Found(n, p) => n }) == i;
    ensures (match result {
        slots::MaybeRef::Missing => vec::get(old(*v), i),
        slots::MaybeRef::Found(n, p) => *p,
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Result::Err(absent) => { step_until(function.exit); },
        Result::Ok(projected) => { step_until(function.exit); },
    }
}

fn slots::find_mut<T>(v: &mut Vec<T>, i: usize) -> slots::MaybeRef<&mut T> {
    ensures *v == old(*v);
    ensures (match result { slots::MaybeRef::Missing => true, slots::MaybeRef::Found(n, p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { slots::MaybeRef::Missing => false, slots::MaybeRef::Found(n, p) => true }) implies
        i < vec::len(old(*v));
    ensures (match result { slots::MaybeRef::Missing => i, slots::MaybeRef::Found(n, p) => n }) == i;
    ensures (match result {
        slots::MaybeRef::Missing => vec::get(old(*v), i),
        slots::MaybeRef::Found(n, p) => *p,
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Result::Err(absent) => { step_until(function.exit); },
        Result::Ok(projected) => { step_until(function.exit); },
    }
}

fn slots::occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    ensures v.len() <= i implies result == false;
    ensures i < v.len() implies result == (match old(v[i]) { Option::None => false, Option::Some(b) => true });
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        slots::MaybeRef::Missing => { step_until(function.exit); },
        slots::MaybeRef::Found(n, x) => {
            have (match item {
                slots::MaybeRef::Missing => Option<*const Option<Box<T>>>::None,
                slots::MaybeRef::Found(number, field) => Option<*const Option<Box<T>>>::Some(field),
            }) == Option<*const Option<Box<T>>>::Some(x);
            unfold(read_contents<Option<Box<T>>>(Option<*const Option<Box<T>>>::Some(x)));
            unfold(read_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            match *x {
                Option::None => { step_until(function.exit); },
                Option::Some(b) => { step_until(function.exit); },
            }
        },
    }
}

fn slots::take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    ensures old(v.len()) <= i implies result == Option<Box<T>>::None;
    ensures old(v.len()) <= i implies *v == old(*v);
    ensures i < old(v.len()) implies result == old(v[i]);
    ensures i < old(v.len()) implies *v == vec::set(old(*v), i, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        slots::MaybeRef::Missing => {
            have (match item {
                slots::MaybeRef::Missing => Option<*mut Option<Box<T>>>::None,
                slots::MaybeRef::Found(number, field) => Option<*mut Option<Box<T>>>::Some(field),
            }) == Option<*mut Option<Box<T>>>::None;
            step_until(function.exit);
        },
        slots::MaybeRef::Found(n, x) => {
            have (match item {
                slots::MaybeRef::Missing => Option<*mut Option<Box<T>>>::None,
                slots::MaybeRef::Found(number, field) => Option<*mut Option<Box<T>>>::Some(field),
            }) == Option<*mut Option<Box<T>>>::Some(x);
            unfold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            step_until(statement(0).statement(0).call(0).entry);
            step();
            have *x == Option<Box<T>>::None;
            fold(Option<Box<T>>(Option<Box<T>>::None));
            fold(write_slot<Option<Box<T>>>(x));
            fold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            step_until(function.exit);
        },
    }
}

fn slots::count<T>(v: &Vec<Option<Box<T>>>, i: usize) -> usize {
    ensures result == vec::len(old(*v));
} by { step_until(function.exit); }

fn slots::count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> usize {
    ensures result == vec::len(old(*v));
} by { step_until(function.exit); }
