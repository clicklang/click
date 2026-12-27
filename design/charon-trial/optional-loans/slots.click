import click::rust::vec;
verifying "slots.rs";

fn slots::lookup<T>(v: &Vec<T>, i: usize) -> Option<&T> {
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < vec::len(old(*v));
    ensures (match result {
        Option::None => vec::get(old(*v), i),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), i);
} by { step_until(function.exit); }

fn slots::lookup_mut<T>(v: &mut Vec<T>, i: usize) -> Option<&mut T> {
    ensures *v == old(*v);
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= i;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        i < vec::len(old(*v));
    ensures (match result {
        Option::None => vec::get(old(*v), i),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), i);
} by { step_until(function.exit); }

fn slots::front<T>(v: &Vec<T>) -> Option<&T> {
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures (match result {
        Option::None => vec::get(old(*v), 0u64),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), 0u64);
} by { step_until(function.exit); }

fn slots::back<T>(v: &Vec<T>) -> Option<&T> {
    ensures (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures 0u64 < vec::len(old(*v)) implies (match result {
        Option::None => vec::get(old(*v), vec::len(old(*v)) - 1),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), vec::len(old(*v)) - 1);
} by { step_until(function.exit); }

fn slots::occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    ensures v.len() <= i implies result == false;
    ensures i < v.len() implies result == (match old(v[i]) { Option::None => false, Option::Some(b) => true });
} by {
    step_until(statement(0).call(0).entry);
    step();
    match statement(0).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            unfold(read_contents<Option<Box<T>>>(statement(0).call(0).result));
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
    step();
    match statement(0).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            step_until(statement(0).statement(0).call(0).entry);
            step();
            have *x == Option<Box<T>>::None;
            fold(Option<Box<T>>(Option<Box<T>>::None));
            fold(write_slot<Option<Box<T>>>(x));
            fold(write_item<Option<Box<T>>>(statement(0).call(0).result));
            step_until(function.exit);
        },
    }
}
