import click::rust::vec;
verifying "slots.rs";

// Only one variant is active. Each hit must expose exactly the original loan.
fn slots::choose<T>(v: &Vec<T>, i: usize, plain: bool) -> slots::Slot<&T> {
    ensures (match result {
        slots::Slot::Missing => true,
        slots::Slot::Plain(p) => false,
        slots::Slot::Indexed(n, p) => false,
    }) implies vec::len(old(*v)) <= i;
    ensures (match result {
        slots::Slot::Missing => false,
        slots::Slot::Plain(p) => true,
        slots::Slot::Indexed(n, p) => true,
    }) implies i < vec::len(old(*v));
    ensures (match result {
        slots::Slot::Missing => i,
        slots::Slot::Plain(p) => i,
        slots::Slot::Indexed(n, p) => n,
    }) == i;
    ensures (match result {
        slots::Slot::Missing => vec::get(old(*v), i),
        slots::Slot::Plain(p) => *p,
        slots::Slot::Indexed(n, p) => *p,
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => {
            if plain == true {
                step_until(function.exit);
            } else {
                step_until(function.exit);
            }
        },
    }
}

fn slots::choose_mut<T>(v: &mut Vec<T>, i: usize, plain: bool) -> slots::Slot<&mut T> {
    ensures *v == old(*v);
    ensures (match result {
        slots::Slot::Missing => true,
        slots::Slot::Plain(p) => false,
        slots::Slot::Indexed(n, p) => false,
    }) implies vec::len(old(*v)) <= i;
    ensures (match result {
        slots::Slot::Missing => false,
        slots::Slot::Plain(p) => true,
        slots::Slot::Indexed(n, p) => true,
    }) implies i < vec::len(old(*v));
    ensures (match result {
        slots::Slot::Missing => i,
        slots::Slot::Plain(p) => i,
        slots::Slot::Indexed(n, p) => n,
    }) == i;
    ensures (match result {
        slots::Slot::Missing => vec::get(old(*v), i),
        slots::Slot::Plain(p) => *p,
        slots::Slot::Indexed(n, p) => *p,
    }) == vec::get(old(*v), i);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Option::None => { step_until(function.exit); },
        Option::Some(projected) => {
            if plain == true {
                step_until(function.exit);
            } else {
                step_until(function.exit);
            }
        },
    }
}

fn slots::occupied<T>(v: &Vec<Option<Box<T>>>, i: usize, plain: bool) -> bool {
    ensures v.len() <= i implies result == false;
    ensures i < v.len() implies result == (match old(v[i]) { Option::None => false, Option::Some(b) => true });
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        slots::Slot::Missing => { step_until(function.exit); },
        slots::Slot::Plain(x) => {
            have (match item {
                slots::Slot::Missing => Option<*const Option<Box<T>>>::None,
                slots::Slot::Plain(field) => Option<*const Option<Box<T>>>::Some(field),
                slots::Slot::Indexed(number, field) => Option<*const Option<Box<T>>>::Some(field),
            }) == Option<*const Option<Box<T>>>::Some(x);
            unfold(read_contents<Option<Box<T>>>(Option<*const Option<Box<T>>>::Some(x)));
            unfold(read_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            match *x {
                Option::None => { step_until(function.exit); },
                Option::Some(b) => { step_until(function.exit); },
            }
        },
        slots::Slot::Indexed(n, x) => {
            have (match item {
                slots::Slot::Missing => Option<*const Option<Box<T>>>::None,
                slots::Slot::Plain(field) => Option<*const Option<Box<T>>>::Some(field),
                slots::Slot::Indexed(number, field) => Option<*const Option<Box<T>>>::Some(field),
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

fn slots::take<T>(v: &mut Vec<Option<Box<T>>>, i: usize, plain: bool) -> Option<Box<T>> {
    ensures old(v.len()) <= i implies result == Option<Box<T>>::None;
    ensures old(v.len()) <= i implies *v == old(*v);
    ensures i < old(v.len()) implies result == old(v[i]);
    ensures i < old(v.len()) implies *v == vec::set(old(*v), i, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        slots::Slot::Missing => {
            have (match item {
                slots::Slot::Missing => Option<*mut Option<Box<T>>>::None,
                slots::Slot::Plain(field) => Option<*mut Option<Box<T>>>::Some(field),
                slots::Slot::Indexed(number, field) => Option<*mut Option<Box<T>>>::Some(field),
            }) == Option<*mut Option<Box<T>>>::None;
            step_until(function.exit);
        },
        slots::Slot::Plain(x) => {
            have (match item {
                slots::Slot::Missing => Option<*mut Option<Box<T>>>::None,
                slots::Slot::Plain(field) => Option<*mut Option<Box<T>>>::Some(field),
                slots::Slot::Indexed(number, field) => Option<*mut Option<Box<T>>>::Some(field),
            }) == Option<*mut Option<Box<T>>>::Some(x);
            unfold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            step_until(statement(0).statement(1).call(0).entry);
            step();
            have *x == Option<Box<T>>::None;
            fold(Option<Box<T>>(Option<Box<T>>::None));
            fold(write_slot<Option<Box<T>>>(x));
            fold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            step_until(function.exit);
        },
        slots::Slot::Indexed(n, x) => {
            have (match item {
                slots::Slot::Missing => Option<*mut Option<Box<T>>>::None,
                slots::Slot::Plain(field) => Option<*mut Option<Box<T>>>::Some(field),
                slots::Slot::Indexed(number, field) => Option<*mut Option<Box<T>>>::Some(field),
            }) == Option<*mut Option<Box<T>>>::Some(x);
            unfold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[i]);
            step_until(statement(0).statement(2).call(0).entry);
            step();
            have *x == Option<Box<T>>::None;
            fold(Option<Box<T>>(Option<Box<T>>::None));
            fold(write_slot<Option<Box<T>>>(x));
            fold(write_item<Option<Box<T>>>(Option<*mut Option<Box<T>>>::Some(x)));
            step_until(function.exit);
        },
    }
}

fn slots::count<T>(v: &Vec<Option<Box<T>>>, i: usize, plain: bool) -> usize {
    ensures result == vec::len(old(*v));
} by { step_until(function.exit); }

fn slots::nested_mut<T>(v: &mut Vec<T>, i: usize, plain: bool, left: bool) -> Result<slots::Slot<&mut T>, slots::Slot<&mut T>> {
    ensures *v == old(*v);
} by {
    if left == true {
        step_until(function.exit);
    } else {
        step_until(function.exit);
    }
}

fn slots::count_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, plain: bool, left: bool) -> usize {
    ensures result == vec::len(old(*v));
}

fn slots::either_mut<T>(v: &mut Vec<T>, i: usize, j: usize, left: bool) -> Result<&mut T, &mut T> {
    requires (if left == true { i } else { j }) < v.len();
    ensures *v == old(*v);
    ensures (match result {
        Result::Ok(p) => *p,
        Result::Err(p) => *p,
    }) == vec::get(old(*v), if left == true { i } else { j });
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        have i < vec::len(old(*v));
        step_until(statement(0).statement(0).call(0).entry);
        let { result: item } = step();
        match item {
            Option::None => {
                have vec::len(old(*v)) <= i;
                have false;
                close();
            },
            Option::Some(p) => { step_until(function.exit); },
        }
    } else {
        have (if left == true { i } else { j }) == j;
        have j < vec::len(old(*v));
        step_until(statement(0).statement(1).call(0).entry);
        let { result: item } = step();
        match item {
            Option::None => {
                have vec::len(old(*v)) <= j;
                have false;
                close();
            },
            Option::Some(p) => { step_until(function.exit); },
        }
    }
}

fn slots::count_either_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> usize {
    requires (if left == true { i } else { j }) < v.len();
    ensures result == vec::len(old(*v));
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        step_until(function.exit);
    } else {
        have (if left == true { i } else { j }) == j;
        step_until(function.exit);
    }
}

fn slots::lookup<T>(v: &Vec<T>, i: usize, j: usize, left: bool) -> Result<&T, &T> {
    requires (if left == true { i } else { j }) < v.len();
    ensures *(match result { Result::Ok(p) => p, Result::Err(q) => q })
        == vec::get(old(*v), if left == true { i } else { j });
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        have i < vec::len(old(*v));
        step_until(function.exit);
    } else {
        have (if left == true { i } else { j }) == j;
        have j < vec::len(old(*v));
        step_until(function.exit);
    }
}

fn slots::present<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> bool {
    requires (if left == true { i } else { j }) < v.len();
    ensures result == (match vec::get(old(*v), if left == true { i } else { j }) {
        Option::None => false,
        Option::Some(b) => true,
    });
}

fn slots::lookup_mut<T>(v: &mut Vec<T>, i: usize, j: usize, left: bool) -> Result<&mut T, &mut T> {
    requires (if left == true { i } else { j }) < v.len();
    ensures *v == old(*v);
    ensures *(match result { Result::Ok(p) => p, Result::Err(q) => q })
        == vec::get(old(*v), if left == true { i } else { j });
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        have i < vec::len(old(*v));
        step_until(function.exit);
    } else {
        have (if left == true { i } else { j }) == j;
        have j < vec::len(old(*v));
        step_until(function.exit);
    }
}

fn slots::take_selected<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> Option<Box<T>> {
    requires (if left == true { i } else { j }) < v.len();
    ensures result == vec::get(old(*v), if left == true { i } else { j });
    ensures *v == vec::set(old(*v), if left == true { i } else { j }, Option<Box<T>>::None);
} by {
    step_until(statement(0).call(0).entry);
    let { result: item } = step();
    match item {
        Result::Ok(slot) => {
            have (match item { Result::Ok(p) => p, Result::Err(q) => q }) == slot;
            step_until(statement(0).statement(0).call(0).entry);
            step();
            have contains(
                memory((match item { Result::Ok(x) => x, Result::Err(y) => y })[0..1]),
                statement(0).statement(0).call(0).footprint
            );
            if left == true {
                have (if left == true { i } else { j }) == i;
                step_until(function.exit);
            } else {
                have (if left == true { i } else { j }) == j;
                step_until(function.exit);
            }
        },
        Result::Err(slot) => {
            have (match item { Result::Ok(p) => p, Result::Err(q) => q }) == slot;
            if left == true {
                have (if left == true { i } else { j }) == i;
                step_until(function.exit);
            } else {
                have (if left == true { i } else { j }) == j;
                step_until(function.exit);
            }
        },
    }
}

fn slots::label_mut<T>(v: &mut Vec<T>, i: usize, tagged: bool, left: bool) -> slots::Located<&mut T> {
    requires i < v.len();
    ensures *v == old(*v);
    ensures *(match result {
        slots::Located::Direct(slot) => slot,
        slots::Located::Reported(n, item) => match item {
            Result::Ok(p) => p,
            Result::Err(q) => q,
        },
    }) == old(v[i]);
} by {
    if tagged == true {
        if left == true {
            step_until(function.exit);
        } else {
            step_until(function.exit);
        }
    } else {
        step_until(function.exit);
    }
}

fn slots::drop_label_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, tagged: bool, left: bool) -> usize {
    requires i < v.len();
    ensures result == vec::len(old(*v));
} by { step_until(function.exit); }

fn slots::pick_mut<T>(v: &mut Vec<T>, i: usize, j: usize, left: bool) -> Result<Option<&mut T>, Option<&mut T>> {
    owns *v;
    consumes Vec<T>(*v);
    produces optional_loan<T>(v, if left == true { i } else { j }, old(*v));
    produces write_item<T>(match result {
        Result::Ok(first) => first,
        Result::Err(second) => second,
    });
    ensures *v == old(*v);
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        step_until(function.exit);
    } else {
        have (if left == true { i } else { j }) == j;
        step_until(function.exit);
    }
}

fn slots::measure_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize, left: bool) -> usize {
    ensures result == vec::len(old(*v));
} by {
    if left == true {
        have (if left == true { i } else { j }) == i;
        step_until(function.exit);
    } else {
        have (if left == true { i } else { j }) == j;
        step_until(function.exit);
    }
}

fn slots::pair<T>(v: &Vec<T>, i: usize, j: usize) -> (&T, usize, &T) {
    requires i < v.len();
    requires j < v.len();
    ensures *result.0 == old(v[i]);
    ensures result.1 == i;
    ensures *result.2 == old(v[j]);
} by { step_until(function.exit); }

fn slots::both<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize) -> bool {
    requires i < v.len();
    requires j < v.len();
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[j] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None and v[j] != Option<Box<T>>::None implies result == true;
}

fn slots::repeat<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    requires i < v.len();
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None implies result == true;
}

fn slots::tagged_pair<T>(v: &Vec<T>, i: usize, j: usize, plain: bool) -> (slots::Slot<&T>, slots::Slot<&T>) {
    ensures (match result.0 {
        slots::Slot::Missing => i,
        slots::Slot::Plain(p) => i,
        slots::Slot::Indexed(n, p) => n,
    }) == i;
    ensures (match result.1 {
        slots::Slot::Missing => j,
        slots::Slot::Plain(p) => j,
        slots::Slot::Indexed(n, p) => n,
    }) == j;
} by { step_until(function.exit); }

fn slots::count_pair<T>(v: &Vec<Option<Box<T>>>, i: usize, j: usize, plain: bool) -> usize {
    ensures result == vec::len(old(*v));
}

fn slots::halves_mut<T>(v: &mut Vec<T>, mid: usize) -> (&mut [T], usize, &mut [T]) {
    requires mid <= v.len();
    ensures *v == old(*v);
    ensures vec::offset_mut<T>(result.0) == mid;
    ensures vec::width_mut<T>(result.0) == vec::len(old(*v)) - mid;
    ensures result.1 == mid;
    ensures vec::offset_mut<T>(result.2) == 0u64;
    ensures vec::width_mut<T>(result.2) == mid;
} by { step_until(function.exit); }

fn slots::take_start<T>(v: &mut Vec<Option<Box<T>>>, mid: usize) -> Option<Box<T>> {
    requires mid < v.len();
    ensures result == old(v[mid]);
    ensures *v == vec::set(old(*v), mid, Option<Box<T>>::None);
}

fn slots::mix_mut<T>(v: &mut Vec<T>, mid: usize, j: usize) -> (&mut T, &mut [T]) {
    requires mid <= v.len();
    requires j < v.len() - mid;
    ensures *v == old(*v);
    ensures *result.0 == old(v[mid + j]);
    ensures vec::width_mut<T>(result.1) == mid;
} by { step_until(function.exit); }

fn slots::consume<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, j: usize) -> Option<Box<T>> {
    requires mid <= v.len();
    requires j < v.len() - mid;
    ensures result == old(v[mid + j]);
    ensures *v == vec::set(old(*v), mid + j, Option<Box<T>>::None);
}

fn slots::across<T>(v: &Vec<T>, mid: usize, i: usize, j: usize) -> (&T, &T) {
    requires mid <= v.len();
    requires i < mid;
    requires j < v.len() - mid;
    ensures *result.0 == old(v[i]);
    ensures *result.1 == old(v[mid + j]);
} by {
    step_until(function.exit);
}

fn slots::inspect_across<T>(v: &Vec<Option<Box<T>>>, mid: usize, i: usize, j: usize) -> bool {
    requires mid <= v.len();
    requires i < mid;
    requires j < v.len() - mid;
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[mid + j] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None and v[mid + j] != Option<Box<T>>::None implies result == true;
}

fn slots::across_mut<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) -> (&mut T, &mut T) {
    requires mid <= v.len();
    requires i < mid;
    requires j < v.len() - mid;
    ensures *v == old(*v);
    ensures *result.0 == old(v[i]);
    ensures *result.1 == old(v[mid + j]);
} by {
    step_until(statement(1).call(0).entry);
    let { result: a } = step();
    step_until(statement(1).call(1).entry);
    let { result: b } = step();
    have separate(memory(*v), memory((a as (uint8*))[0..sizeof(T)]));
    have separate(memory((b as (uint8*))[0..sizeof(T)]), memory((a as (uint8*))[0..sizeof(T)]));
    have separate(statement(1).call(1).footprint, memory((a as (uint8*))[0..sizeof(T)]));
    have *a == at(statement(1).call(1).entry, *a);
    have *a == at(statement(1).call(0).effect, *a);
    step_until(function.exit);
}

fn slots::again_mut<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) -> (&mut T, &mut T) {
    requires mid <= v.len();
    requires j < mid;
    requires i < v.len() - mid;
    ensures *v == old(*v);
    ensures *result.0 == old(v[j]);
    ensures *result.1 == old(v[mid + i]);
} by { step_until(function.exit); }

// Transfer the existing owners along the swap equalities.
resource payload<T>(x: T) { owns T(x); }

fn slots::exchange<T>(v: &mut Vec<Option<Box<T>>>, mid: usize, i: usize, j: usize) {
    requires mid <= v.len();
    requires i < mid;
    requires j < v.len() - mid;
    ensures *v == vec::set(vec::set(old(*v), i, vec::get(old(*v), mid + j)), mid + j, old(v[i]));
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).call(0).entry);
    have *x == old(v[i]);
    have *y == old(v[mid + j]);
    step();
    have *x == old(v[mid + j]);
    have *y == old(v[i]);
    fold(payload<Option<Box<T>>>(*x));
    unfold(payload<Option<Box<T>>>(*x));
    fold(payload<Option<Box<T>>>(*y));
    unfold(payload<Option<Box<T>>>(*y));
    // Each child restores its slot before the parent rejoins the halves.
    step_until(statement(1).call(1).entry);
    step();
    have *v == vec::set(old(*v), i, old(v[mid + j]));
    step_until(statement(1).call(2).entry);
    step();
    have *v == vec::set(vec::set(old(*v), i, old(v[mid + j])), mid + j, old(v[i]));
    step_until(function.exit);
}
