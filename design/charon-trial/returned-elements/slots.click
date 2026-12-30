import click::rust::vec;

verifying "slots.rs";

fn returned_elements::element<T>(v: &Vec<T>, i: usize) -> &T {
    requires i < v.len();
    ensures *result == v[i];
}

fn returned_elements::element_mut<T>(v: &mut Vec<T>, i: usize) -> &mut T {
    requires i < v.len();
    ensures *result == old(v[i]);
}

fn returned_elements::take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == Option<Box<T>>::None;
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

fn returned_elements::occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    requires i < v.len();
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None implies result == true;
}

// Named references and reborrows can return the original slot.
fn returned_elements::slot<T>(backing: &Vec<Option<Box<T>>>, n: usize) -> &Option<Box<T>> {
    requires n < backing.len();
    ensures *result == backing[n];
}

fn returned_elements::slot_mut<T>(items: &mut Vec<Option<Box<T>>>, n: usize) -> &mut Option<Box<T>> {
    requires n < items.len();
    ensures *result == old(items[n]);
}

// An intermediate helper forwards the loan, including the right to end it.
fn returned_elements::forward<T>(v: &Vec<Option<Box<T>>>, i: usize) -> &Option<Box<T>> {
    requires i < v.len();
    ensures *result == v[i];
}

fn returned_elements::forward_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> &mut Option<Box<T>> {
    requires i < v.len();
    ensures *result == old(v[i]);
}

fn returned_elements::take_if_full<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == Option<Box<T>>::None;
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

fn returned_elements::read<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, other: C) -> C {
    requires i < v.len();
    ensures v[i] == old(v[i]);
    ensures match old(v[i]) { Option::Some(b) => (result == old(*b)), Option::None => (result == other) };
} by {
    step_until(call(0).entry);
    let { result: slot } = step();
    have *slot == old(v[i]);
    match *slot {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            observe(element_view<Vec<Option<Box<C>>>, Option<Box<C>>>(slot, *v));
            observe(Option<Box<C>>(*slot));
            observe(Box<C>(p));
            have viewable(memory((p as (uint8*))[0..sizeof(C)]));
            step_until(function.exit);
            have result == old(*p);
        },
    }
}

fn returned_elements::update<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: T) {
    requires forall (q: Option<Box<T>>) { v[i] == q implies Destruct::ready<Option<Box<T>>>(q) };
    requires v[i] == Option<Box<T>>::None implies Destruct::ready<T>(x);
    requires i < v.len();
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
    ensures match v[i] { Option::Some(b) => (*b == x), Option::None => true };
    ensures v[i] == old(v[i]);
} by {
    step_until(call(0).entry);
    let { result: slot } = step();
    have *slot == old(v[i]);
    match *slot {
        Option::None => {
            have old(v[i]) == Option<Box<T>>::None;
            have Destruct::ready<T>(x);
            step_until(function.exit);
            have *v == at(call(mem::drop<T>, 1).entry, *v);
        },
        Option::Some(p) => {
            unfold(Option<Box<T>>(*slot));
            unfold(Box<T>(p));
            have separate(memory(*slot), memory((p as (uint8*))[0..sizeof(T)]));
            // The implicit drop consumes the old T while the box stays in place.
            step_until(call(1).entry);
            have *slot == Option<Box<T>>::Some(p);
            have old(v[i]) == Option<Box<T>>::Some(p);
            instantiate(forall (q: Option<Box<T>>) { old(v[i]) == q implies old(Destruct::ready<Option<Box<T>>>(q)) }, Option<Box<T>>::Some(p));
            have separate(memory(*v), memory((p as (uint8*))[0..sizeof(T)]));
            have *p == old(*p);
            step();
            have *slot == at(call(1).entry, *slot);
            step_until(call(2).entry);
            have separate(statement(0).statement(0).region(9).footprint, memory(*slot));
            have *slot == at(statement(0).statement(0).region(9).entry, *slot);
            have *p == x;
            // Returning the loan cannot overwrite the payload.
            have separate(memory(*v), memory((p as (uint8*))[0..sizeof(T)]));
            fold(Box<T>(p));
            fold(Option<Box<T>>(*slot));
            step_until(function.exit);
            // The final match reads through its bound pointer at loan expiry.
            // Name that read even when the ordinary load already reduces to x.
            have at(call(2).effect, exact(*p)) == x;
        },
    }
}

// Reassigning i does not change the saved index.
fn returned_elements::snapshot(v: &mut Vec<u32>, i: usize, j: usize, x: u32) -> u32 {
    requires i < v.len();
    requires j < v.len();
    requires i != j;
    ensures v[old(i)] == x;
    ensures result == old(v[j]);
} by {
    step_until(statement(3).entry);
    have i == j;
    have v[old(i)] == x;
    have v.len() == old(v.len());
    have j < v.len();
    have j != old(i);
    instantiate(forall (k: usize) { k < v.len() and k != old(i) implies v[k] == old(v[k]) }, j);
    have v[j] == old(v[j]);
    step_until(function.exit);
    have result == v[j];
}

fn returned_elements::dual(v: &Vec<u32>, i: usize, j: usize) -> bool {
    requires i < v.len();
    requires j < v.len();
    ensures v[i] == v[j] implies result == true;
    ensures v[i] != v[j] implies result == false;
}

fn returned_elements::bypass(v: &mut Vec<u32>, i: usize, flag: bool) -> u32 {
    requires i < v.len();
    ensures flag == true implies result == 7u32;
    ensures flag == false implies result == 3u32;
}

fn returned_elements::edit_cell<C: Copy>(v: &mut Vec<Vec<C>>, i: usize, j: usize, x: C, change: bool) {
    requires i < v.len();
    requires j < vec::len(v[i]);
    ensures change implies vec::get(v[i], j) == x;
    ensures change == false implies vec::get(v[i], j) == old(vec::get(v[i], j));
}

fn returned_elements::read_cell<C: Copy>(v: &Vec<Vec<C>>, i: usize, j: usize) -> C {
    requires i < v.len();
    requires j < vec::len(v[i]);
    ensures result == vec::get(v[i], j);
}

fn returned_elements::flag(v: &Vec<bool>, i: usize) -> bool {
    requires i < v.len();
    ensures result == v[i];
}

// Moving the returned option out of the vector preserves its allocation and payload.
fn returned_elements::extract<T>(x: T) -> T {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let { result: ptr } = step();
    step_until(statement(1).call(1).entry);
    have *ptr == x;
    fold(Box<T>(ptr));
    fold(Option<Box<T>>(Option<Box<T>>::Some(ptr)));
    let full = statement(2).call(0).entry;
    step_until(full);
    have vec::get(v, 0u64) == Option<Box<T>>::Some(ptr);
    have 0u64 < vec::len(v);
    step();
    step_until(statement(3).call(0).entry);
    have *slot == Option<Box<T>>::Some(ptr);
    unfold(Option<Box<T>>(*slot));
    unfold(Box<T>(ptr));
    have separate(memory((ptr as (uint8*))[0..sizeof(T)]), memory(*slot));
    have *ptr == x;
    let { result: taken } = step();
    have taken == Option<Box<T>>::Some(ptr);
    have *ptr == x;
    fold(Box<T>(ptr));
    fold(Option<Box<T>>(taken));
    step_until(statement(4).entry);
    have value == ptr;
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<T>>::None;
    unfold(Box<T>(value));
    have *value == x;
    let push = statement(4).call(0).entry;
    step_until(statement(5).call(0).entry);
    have vec::len(v) == 2u64;
    have vec::get(v, 1u64) == Option<Box<T>>::None;
    instantiate(forall (k: usize) { k < vec::len(at(push, v)) implies vec::get(v, k) == vec::get(at(push, v), k) }, 0u64);
    have vec::get(v, 0u64) == vec::get(at(push, v), 0u64) by {
        apply(0u64 < vec::len(at(push, v)) implies vec::get(v, 0u64) == vec::get(at(push, v), 0u64));
    }
    have vec::get(v, 0u64) == Option<Box<T>>::None;
    have forall (j: usize) { j < vec::len(v) implies Destruct::ready<Option<Box<T>>>(vec::get(v, j)) } by {
        intro() {
            intro() {
                have j < 2u64;
                if j == 0u64 { close(); } else {
                    have j == 1u64;
                    close();
                }
            }
        }
    }
    step_until(statement(6).entry);
    have *value == at(statement(5).call(Vec::drop<core::option::Option<Box<T>>>, 0).entry, *value);
    have *value == x;
    step_until(function.exit);
}

// This helper writes to the box before it returns the slot.
fn returned_elements::touch(v: &mut Vec<Box<u32>>, i: usize) -> &mut Box<u32> {
    requires i < v.len();
    ensures *result == old(v[i]);
    ensures **result == 7u32;
} by {
    step_until(statement(1).entry);
    have *r == old(v[i]);
    unfold(Box<u32>(*r));
    have separate(memory(*r), memory(**r));
    step_until(statement(1).region(2).entry);
    step();
    have separate(statement(1).region(2).footprint, memory(*r));
    have *r == at(statement(1).entry, *r);
    have **r == 7u32;
    fold(Box<u32>(*r));
    step_until(function.exit);
}

fn returned_elements::changed() -> u32 {
    ensures result == 7u32;
} by {
    step_until(statement(1).call(0).entry);
    have vec::len(v) == 0u64;
    let { result: p } = step();
    step_until(statement(1).call(1).entry);
    have *p == 3u32;
    fold(Box<u32>(p));
    step_until(statement(2).call(0).entry);
    have vec::get(v, 0u64) == p;
    have 0u64 < vec::len(v);
    step();
    step_until(statement(3).entry);
    have *ptr == p;
    have **ptr == 7u32;
    step_until(function.exit);
}

// A wrapper can bind the index to a literal and reorder the inputs.
fn returned_elements::first<T>(v: &Vec<T>) -> &T {
    requires 0u64 < v.len();
    ensures *result == v[0u64];
}

fn returned_elements::at_mut<T>(index: usize, values: &mut Vec<T>) -> &mut T {
    requires index < values.len();
    ensures *result == old(values[index]);
}

fn returned_elements::first_mut<T>(v: &mut Vec<T>) -> &mut T {
    requires 0u64 < v.len();
    ensures *result == old(v[0u64]);
}

fn returned_elements::replace_first(v: &mut Vec<u32>, x: u32) -> u32 {
    requires 0u64 < v.len();
    ensures result == old(v[0u64]);
    ensures v[0u64] == x;
    ensures v.len() == old(v.len());
}

// A shared return from an exclusive input must give back the right to write.
fn returned_elements::inspect<T>(v: &mut Vec<T>, i: usize) -> &T {
    requires i < v.len();
    ensures *result == v[i];
}

fn returned_elements::inspect_then_write(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == x;
}

// Only b provides the slot, even when both vectors have the same lifetime.
fn returned_elements::second<T>(_a: &Vec<T>, b: &Vec<T>, i: usize) -> &T {
    views *_a as backing;
    requires i < b.len();
    ensures *result == b[i];
}

fn returned_elements::second_read(a: &Vec<u32>, b: &Vec<u32>, i: usize) -> u32 {
    requires i < b.len();
    ensures result == b[i];
}

fn returned_elements::choose_mut<T>(_left: &mut Vec<T>, right: &mut Vec<T>, i: usize) -> &mut T {
    requires i < right.len();
    ensures *result == old(right[i]);
}

fn returned_elements::update_right(a: &mut Vec<u32>, b: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    requires i < b.len();
    ensures b[i] == x;
    ensures result == old(b[i]);
} by {
    step_until(statement(1).call(0).entry);
    let { result: cell } = step();
    have separate(memory(*a), memory(*cell));
    have separate(memory(*a), memory(*b));
    // Keep a's header through the store to b's slot and the expiry of that loan.
    step_until(statement(1).region(14).entry);
    have *a == at(statement(1).call(0).effect, *a);
    step();
    have separate(statement(1).region(14).footprint, memory(*a));
    have *a == at(statement(1).region(14).entry, *a);
    have *a == at(statement(1).call(0).effect, *a);
    step_until(statement(1).call(1).entry);
    step();
    have separate(statement(1).call(1).footprint, memory(*a));
    have *a == at(statement(1).call(1).entry, *a);
    step_until(function.exit);
}

// This wrapper changes the cell itself before forwarding it.
fn returned_elements::set(v: &mut Vec<u32>, i: usize, x: u32) -> &mut u32 {
    requires i < v.len();
    ensures *result == x;
}

fn returned_elements::set_again(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    requires i < v.len();
    ensures v[i] == 42u32;
    ensures result == x;
}

// Specialize slot_mut at a concrete payload and pass a computed index.
fn returned_elements::take_next(v: &mut Vec<Option<Box<u32>>>, i: usize) -> Option<Box<u32>> {
    requires i < v.len();
    requires i + 1u64 < v.len();
    ensures result == old(v[i + 1u64]);
    ensures v[i + 1u64] == Option<Box<u32>>::None;
    ensures v[i] == old(v[i]);
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).entry);
    step_until(function.exit);
    have i < v.len();
    have i != at(statement(1).entry, j);
    instantiate(forall (k: usize) { k < v.len() and k != at(statement(1).entry, j) implies v[k] == old(v[k]) }, i);
}
