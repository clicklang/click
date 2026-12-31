import click::rust::vec;
verifying "slots.rs";

fn loans::wrapped<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    requires 0u64 < v.len();
    ensures result == old(v[0u64]);
    ensures v.len() == old(v.len());
    ensures v[0u64] == Option<Box<T>>::None;
}

fn loans::shared<T>(v: &Vec<Option<Box<T>>>) -> bool {
    ensures old(v.len()) == 0u64 implies result == false;
    ensures 0u64 < old(v.len()) implies result == true;
}

fn loans::exclusive<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    ensures old(v.len()) == 0u64 implies result == false;
    ensures 0u64 < old(v.len()) implies result == true;
}

fn loans::items<T>(v: &Vec<T>) -> Iter<T> {
    ensures vec::source(result) == old(*v);
    ensures vec::remaining(result) == old(v.len());
    ensures vec::position(result) == 0u64;
} by { step_until(function.exit); }

fn loans::items_mut<T>(v: &mut Vec<T>) -> IterMut<T> {
    ensures *v == old(*v);
    ensures vec::source_mut(result) == old(*v);
    ensures vec::remaining_mut(result) == old(v.len());
    ensures vec::position_mut(result) == 0u64;
} by { step_until(function.exit); }

fn loans::exchange<T>(v: &mut Vec<Option<Box<T>>>) {
    ensures old(v.len()) <= 1u64 implies *v == old(*v);
    ensures 1u64 < old(v.len()) implies *v == vec::set(vec::set(old(*v), 1u64, old(v[0u64])), 0u64, old(v[1u64]));
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).call(0).entry);
    step();
    match statement(1).call(0).result {
        Option::None => {
            have vec::remaining_mut(at(statement(1).call(0).entry, it)) == 0u64;
            have old(v.len()) == 0u64;
            step_until(function.exit);
            have *v == old(*v);
        },
        Option::Some(x) => {
            unfold(write_item<Option<Box<T>>>(statement(1).call(0).result));
            unfold(write_slot<Option<Box<T>>>(x));
            have *x == old(v[0u64]);
            step_until(statement(1).statement(0).call(0).entry);
            have separate(memory((&it as (uint8*))[0..sizeof(IterMut<Option<Box<T>>>)]), memory(*x));
            step();
            have separate(statement(1).statement(0).call(0).footprint, memory(*x));
            have *x == at(statement(1).statement(0).call(0).entry, *x);
            have *x == old(v[0u64]);
            match statement(1).statement(0).call(0).result {
                Option::None => {
                    have vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it)) == 0u64;
                    have vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it)) == old(v.len()) - 1;
                    have old(v.len()) == 1u64;
                    have separate(memory(*v), memory(*x));
                    // Expire the empty second result while the first slot is open.
                    step_until(statement(1).statement(0).call(1).entry);
                    step();
                    have *v == old(*v);
                    have *x == old(v[0u64]);
                    fold(write_slot<Option<Box<T>>>(x));
                    fold(write_item<Option<Box<T>>>(statement(1).call(0).result));
                    step_until(function.exit);
                    have *v == vec::set(old(*v), 0u64, old(v[0u64]));
                    apply(vec::get_set_same(old(*v), 0u64, old(v[0u64])));
                    have v[0u64] == old(v[0u64]);
                    have forall (k: usize) { k < v.len() implies v[k] == old(v[k]) } by {
                        intro() { intro() { have k == 0u64; close(); } }
                    }
                    apply(vec::extensionality(*v, old(*v)));
                },
                Option::Some(y) => {
                    have 0u64 < vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it));
                    have vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it)) == old(v.len()) - 1;
                    have 1u64 < old(v.len());
                    unfold(write_item<Option<Box<T>>>(statement(1).statement(0).call(0).result));
                    unfold(write_slot<Option<Box<T>>>(y));
                    have *y == vec::get(vec::source_mut(at(statement(1).statement(0).call(0).entry, it)), vec::position_mut(at(statement(1).statement(0).call(0).entry, it)));
                    have *y == old(v[1u64]);
                    have at(statement(1).call(0).effect, *x) == old(v[0u64]);
                    have *x == old(v[0u64]);
                    have *y == old(v[1u64]);
                    step_until(statement(1).statement(0).statement(1).call(0).entry);
                    have *v == old(*v);
                    have separate(memory(*x), memory(*v));
                    have separate(memory(*y), memory(*v));
                    step();
                    have separate(statement(1).statement(0).statement(1).call(0).footprint, memory(*v));
                    have *v == at(statement(1).statement(0).statement(1).call(0).entry, *v);
                    have *v == old(*v);
                    have *x == old(v[1u64]);
                    have *y == old(v[0u64]);
                    fold(write_slot<Option<Box<T>>>(y));
                    fold(write_item<Option<Box<T>>>(statement(1).statement(0).call(0).result));
                    have separate(memory(*v), memory(*x));
                    step();
                    have *v == vec::set(old(*v), 1u64, old(v[0u64]));
                    have *x == old(v[1u64]);
                    fold(write_slot<Option<Box<T>>>(x));
                    fold(write_item<Option<Box<T>>>(statement(1).call(0).result));
                    step_until(function.exit);
                    have *v == vec::set(vec::set(old(*v), 1u64, old(v[0u64])), 0u64, old(v[1u64]));
                },
            }
        },
    }
}

fn loans::occupied<T>(v: &Vec<Option<Box<T>>>) -> bool {
    ensures 0u64 < old(v.len()) implies result == (match old(v[0u64]) { Option::None => false, Option::Some(b) => true });
    ensures old(v.len()) == 0u64 implies result == false;
} by {
    step_until(statement(1).call(0).entry);
    step();
    match statement(1).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(x) => {
            unfold(read_contents<Option<Box<T>>>(statement(1).call(0).result));
            unfold(read_slot<Option<Box<T>>>(x));
            have *x == vec::get(vec::source(at(statement(1).call(0).entry, it)), vec::position(at(statement(1).call(0).entry, it)));
            have *x == old(v[0u64]);
            match *x {
                Option::None => { step_until(function.exit); },
                Option::Some(b) => { step_until(function.exit); },
            }
        },
    }
}

fn loans::shared_one<T>(v: &Vec<Option<Box<T>>>) -> bool {
    requires v.len() == 1u64;
    ensures result == true;
} by {
    step_until(statement(1).call(0).entry);
    have vec::remaining(it) == 1u64;
    have 0u64 < vec::remaining(it);
    step();
    have vec::remaining(at(statement(1).call(0).effect, it)) == vec::remaining(at(statement(1).call(0).entry, it)) - 1;
    have vec::remaining(at(statement(1).call(0).effect, it)) == 1u64 - 1;
    have vec::remaining(at(statement(1).call(0).effect, it)) == 0u64;
    match statement(1).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            step_until(statement(1).statement(0).call(0).entry);
            have vec::remaining(it) == 0u64;
            step();
            match statement(1).statement(0).call(0).result {
                Option::None => { step_until(function.exit); },
                Option::Some(q) => {
                    have false by { deduce(0u64 < vec::remaining(at(statement(1).statement(0).call(0).entry, it)), vec::remaining(at(statement(1).statement(0).call(0).entry, it)) == 0u64); }
                    close();
                },
            }
        },
    }
}

fn loans::exclusive_one<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    requires v.len() == 1u64;
    ensures result == true;
} by {
    step_until(statement(1).call(0).entry);
    have vec::remaining_mut(it) == 1u64;
    have 0u64 < vec::remaining_mut(it);
    step();
    have vec::remaining_mut(at(statement(1).call(0).effect, it)) == vec::remaining_mut(at(statement(1).call(0).entry, it)) - 1;
    have vec::remaining_mut(at(statement(1).call(0).effect, it)) == 1u64 - 1;
    have vec::remaining_mut(at(statement(1).call(0).effect, it)) == 0u64;
    match statement(1).call(0).result {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            step_until(statement(1).statement(0).call(0).entry);
            have vec::remaining_mut(it) == 0u64;
            step();
            match statement(1).statement(0).call(0).result {
                Option::None => { step_until(function.exit); },
                Option::Some(q) => {
                    have false by { deduce(0u64 < vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it)), vec::remaining_mut(at(statement(1).statement(0).call(0).entry, it)) == 0u64); }
                    close();
                },
            }
        },
    }
}

fn loans::shared_loop<T>(v: &Vec<Option<Box<T>>>) -> bool {
    ensures result == true implies 0u64 < old(v.len());
    ensures result == false implies old(v.len()) == 0u64;
} by {
    step_until(loop(0).entry);
    have separate(memory((&iter as (uint8*))[0u64..sizeof(Iter<Option<Box<T>>>)]), memory(*v)) by close();
    loop {
        decreases vec::remaining(iter);
        invariant vec::remaining(iter) <= old(v.len());
        invariant seen == false implies vec::remaining(iter) == old(v.len());
        invariant seen == true implies 0u64 < old(v.len());
        maintain by {
            step_until(statement(1).call(3).entry);
            step();
            match statement(1).call(3).result {
                Option::Some(x) => { step_until(loop.back_edge); },
                Option::None => { finish(); },
            }
        }
    }
    step_until(function.exit);
}

fn loans::exclusive_loop<T>(v: &mut Vec<Option<Box<T>>>) -> bool {
    ensures result == true implies 0u64 < old(v.len());
    ensures result == false implies old(v.len()) == 0u64;
} by {
    step_until(loop(0).entry);
    loop {
        decreases vec::remaining_mut(iter);
        invariant vec::remaining_mut(iter) <= old(v.len());
        invariant seen == false implies vec::remaining_mut(iter) == old(v.len());
        invariant seen == true implies 0u64 < old(v.len());
        maintain by {
            step_until(statement(1).call(3).entry);
            step();
            match statement(1).call(3).result {
                Option::Some(x) => { step_until(loop.back_edge); },
                Option::None => { finish(); },
            }
        }
    }
    step_until(function.exit);
}
