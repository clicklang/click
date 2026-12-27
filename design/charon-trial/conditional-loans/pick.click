import click::rust::vec;
verifying "pick.rs";

resource at_front<T>(v: *mut Vec<T>, flag: bool, before: Vec<T>) {
    if flag == true { owns optional_loan<T>(v, 0u64, before); }
}

resource at_back<T>(v: *mut Vec<T>, flag: bool, before: Vec<T>) {
    if flag == false { owns last_loan<T>(v, before); }
}

resource untouched<T>(flag: bool, selected: bool, before: Vec<T>) {
    if flag == selected { owns Vec<T>(before); }
}

fn pick::pick<T>(v: &mut Vec<T>, front: bool) -> Option<&mut T> {
    owns *v;
    consumes Vec<T>(*v);
    ensures *v == old(*v);
    produces at_front<T>(v, front, old(*v));
    produces at_back<T>(v, front, old(*v));
    produces write_item<T>(result);
    ensures front == true and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures front == true and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures front == true and 0u64 < vec::len(old(*v)) implies (match result {
        Option::None => vec::get(old(*v), 0u64),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), 0u64);
    ensures front == false and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures front == false and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures front == false and 0u64 < vec::len(old(*v)) implies (match result {
        Option::None => vec::get(old(*v), vec::len(old(*v)) - 1),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), vec::len(old(*v)) - 1);
} by {
    if front == true {
        step_until(function.exit);
        fold(at_front<T>(v, front, old(*v)));
        fold(at_back<T>(v, front, old(*v)));
    } else {
        step_until(function.exit);
        fold(at_front<T>(v, front, old(*v)));
        fold(at_back<T>(v, front, old(*v)));
    }
}

fn pick::choose<T>(a: &mut Vec<T>, b: &mut Vec<T>, left: bool) -> Option<&mut T> {
    owns *a;
    consumes Vec<T>(*a);
    ensures *a == old(*a);
    owns *b;
    consumes Vec<T>(*b);
    ensures *b == old(*b);
    produces at_front<T>(a, left, old(*a));
    produces at_back<T>(b, left, old(*b));
    produces untouched<T>(left, true, old(*b));
    produces untouched<T>(left, false, old(*a));
    produces write_item<T>(result);
    ensures left == true and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*a)) <= 0u64;
    ensures left == true and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*a));
    ensures left == true and 0u64 < vec::len(old(*a)) implies (match result {
        Option::None => vec::get(old(*a), 0u64),
        Option::Some(p) => *p,
    }) == vec::get(old(*a), 0u64);
    ensures left == false and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*b)) <= 0u64;
    ensures left == false and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*b));
    ensures left == false and 0u64 < vec::len(old(*b)) implies (match result {
        Option::None => vec::get(old(*b), vec::len(old(*b)) - 1),
        Option::Some(p) => *p,
    }) == vec::get(old(*b), vec::len(old(*b)) - 1);
} by {
    if left == true {
        step_until(function.exit);
        fold(at_front<T>(a, left, old(*a)));
        fold(at_back<T>(b, left, old(*b)));
        fold(untouched<T>(left, true, old(*b)));
        fold(untouched<T>(left, false, old(*a)));
    } else {
        step_until(function.exit);
        fold(at_front<T>(a, left, old(*a)));
        fold(at_back<T>(b, left, old(*b)));
        fold(untouched<T>(left, true, old(*b)));
        fold(untouched<T>(left, false, old(*a)));
    }
}

fn pick::read<T>(v: &Vec<T>, front: bool) -> Option<&T> {
    ensures front == true and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures front == true and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures front == true and 0u64 < vec::len(old(*v)) implies (match result {
        Option::None => vec::get(old(*v), 0u64),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), 0u64);
    ensures front == false and (match result { Option::None => true, Option::Some(p) => false }) implies
        vec::len(old(*v)) <= 0u64;
    ensures front == false and (match result { Option::None => false, Option::Some(p) => true }) implies
        0u64 < vec::len(old(*v));
    ensures front == false and 0u64 < vec::len(old(*v)) implies (match result {
        Option::None => vec::get(old(*v), vec::len(old(*v)) - 1),
        Option::Some(p) => *p,
    }) == vec::get(old(*v), vec::len(old(*v)) - 1);
} by {
    if front == true {
        step_until(function.exit);
    } else {
        step_until(function.exit);
    }
}

fn pick::take<T>(v: &mut Vec<Option<Box<T>>>, front: bool) -> Option<Box<T>> {
    ensures front == true and old(v.len()) <= 0u64 implies result == Option<Box<T>>::None;
    ensures front == true and old(v.len()) <= 0u64 implies *v == old(*v);
    ensures front == true and 0u64 < old(v.len()) implies result == vec::get(old(*v), 0u64);
    ensures front == true and 0u64 < old(v.len()) implies
        *v == vec::set(old(*v), 0u64, Option<Box<T>>::None);
    ensures front == false and old(v.len()) <= 0u64 implies result == Option<Box<T>>::None;
    ensures front == false and old(v.len()) <= 0u64 implies *v == old(*v);
    ensures front == false and 0u64 < old(v.len()) implies result == vec::get(old(*v), old(v.len()) - 1);
    ensures front == false and 0u64 < old(v.len()) implies
        *v == vec::set(old(*v), old(v.len()) - 1, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    step();
    if front == true {
        unfold(at_front<Option<Box<T>>>(v, front, old(*v)));
        unfold(at_back<Option<Box<T>>>(v, front, old(*v)));
        match statement(0).call(0).result {
            Option::None => {
                have old(v.len()) <= 0u64;
                step_until(function.exit);
            },
            Option::Some(x) => {
                have 0u64 < old(v.len());
                unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                unfold(write_slot<Option<Box<T>>>(x));
                have *x == vec::get(old(*v), 0u64);
                step_until(statement(0).statement(0).call(0).entry);
                step();
                have *x == Option<Box<T>>::None;
                fold(Option<Box<T>>(Option<Box<T>>::None));
                fold(write_slot<Option<Box<T>>>(x));
                fold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                step_until(function.exit);
            },
        }
    } else {
        unfold(at_front<Option<Box<T>>>(v, front, old(*v)));
        unfold(at_back<Option<Box<T>>>(v, front, old(*v)));
        match statement(0).call(0).result {
            Option::None => {
                have old(v.len()) <= 0u64;
                step_until(function.exit);
            },
            Option::Some(x) => {
                have 0u64 < old(v.len());
                unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                unfold(write_slot<Option<Box<T>>>(x));
                have *x == vec::get(old(*v), old(v.len()) - 1);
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
}

fn pick::take_from<T>(a: &mut Vec<Option<Box<T>>>, b: &mut Vec<Option<Box<T>>>, left: bool) -> Option<Box<T>> {
    ensures left == true implies *b == old(*b);
    ensures left == true and old(a.len()) <= 0u64 implies result == Option<Box<T>>::None;
    ensures left == true and old(a.len()) <= 0u64 implies *a == old(*a);
    ensures left == true and 0u64 < old(a.len()) implies result == vec::get(old(*a), 0u64);
    ensures left == true and 0u64 < old(a.len()) implies
        *a == vec::set(old(*a), 0u64, Option<Box<T>>::None);
    ensures left == false implies *a == old(*a);
    ensures left == false and old(b.len()) <= 0u64 implies result == Option<Box<T>>::None;
    ensures left == false and old(b.len()) <= 0u64 implies *b == old(*b);
    ensures left == false and 0u64 < old(b.len()) implies result == vec::get(old(*b), old(b.len()) - 1);
    ensures left == false and 0u64 < old(b.len()) implies
        *b == vec::set(old(*b), old(b.len()) - 1, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    step();
    if left == true {
        unfold(at_front<Option<Box<T>>>(a, left, old(*a)));
        unfold(at_back<Option<Box<T>>>(b, left, old(*b)));
        unfold(untouched<Option<Box<T>>>(left, true, old(*b)));
        unfold(untouched<Option<Box<T>>>(left, false, old(*a)));
        match statement(0).call(0).result {
            Option::None => {
                have old(a.len()) <= 0u64;
                step_until(function.exit);
            },
            Option::Some(x) => {
                have 0u64 < old(a.len());
                unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                unfold(write_slot<Option<Box<T>>>(x));
                have *x == vec::get(old(*a), 0u64);
                step_until(statement(0).statement(0).call(0).entry);
                step();
                have *x == Option<Box<T>>::None;
                fold(Option<Box<T>>(Option<Box<T>>::None));
                fold(write_slot<Option<Box<T>>>(x));
                fold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                step_until(function.exit);
            },
        }
    } else {
        unfold(at_front<Option<Box<T>>>(a, left, old(*a)));
        unfold(at_back<Option<Box<T>>>(b, left, old(*b)));
        unfold(untouched<Option<Box<T>>>(left, true, old(*b)));
        unfold(untouched<Option<Box<T>>>(left, false, old(*a)));
        match statement(0).call(0).result {
            Option::None => {
                have old(b.len()) <= 0u64;
                step_until(function.exit);
            },
            Option::Some(x) => {
                have 0u64 < old(b.len());
                unfold(write_item<Option<Box<T>>>(statement(0).call(0).result));
                unfold(write_slot<Option<Box<T>>>(x));
                have *x == vec::get(old(*b), old(b.len()) - 1);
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
}
