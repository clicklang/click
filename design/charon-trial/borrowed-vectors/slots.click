import click::rust::vec;

verifying "slots.rs";

fn borrowed_vectors::read(v: &Vec<u32>, i: usize) -> u32 {
    requires i < v.len();
    ensures result == v[i];
}

fn borrowed_vectors::write(v: &mut Vec<u32>, i: usize, x: u32) {
    requires i < v.len();
    ensures *v == vec::set(old(*v), i, x);
    ensures v[i] == x;
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

fn borrowed_vectors::copy<C: Copy>(v: &Vec<C>, i: usize) -> C {
    requires i < v.len();
    ensures result == v[i];
}

fn borrowed_vectors::put<C: Copy>(slot: &mut C, value: C) {
    owns *slot;
    ensures *slot == value;
}

fn borrowed_vectors::replace<C: Copy>(v: &mut Vec<C>, i: usize, x: C) -> C {
    requires i < v.len();
    ensures v[i] == x;
    ensures result == x;
}

fn borrowed_vectors::occupied<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    requires i < v.len();
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None implies result == true;
}

fn borrowed_vectors::take<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == Option<Box<T>>::None;
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

fn borrowed_vectors::extract<T>(x: T) -> T {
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

fn borrowed_vectors::flag(v: &Vec<bool>, i: usize) -> bool {
    requires i < v.len();
    ensures result == v[i];
}

// Both shared loans can refer to the very same cell.
fn borrowed_vectors::dual(v: &Vec<u32>, i: usize, j: usize) -> bool {
    requires i < v.len();
    requires j < v.len();
    ensures v[i] == v[j] implies result == true;
    ensures v[i] != v[j] implies result == false;
}

// One arm uses the reference. The other can already borrow the vector again.
fn borrowed_vectors::bypass(v: &mut Vec<u32>, i: usize, flag: bool) -> u32 {
    requires i < v.len();
    ensures flag == true implies result == 7u32;
    ensures flag == false implies result == 3u32;
}

// Reassigning a local cannot change the captured index.
fn borrowed_vectors::snapshot(v: &mut Vec<u32>, i: usize, j: usize, x: u32) -> u32 {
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

fn borrowed_vectors::reborrow(v: &mut Vec<u32>, i: usize, x: u32) -> u32 {
    requires i < v.len();
    ensures result == x;
    ensures v[i] == x;
}

// Pass both the cell and its viewed payload through a call.
fn borrowed_vectors::through_helper<T>(v: &Vec<Option<Box<T>>>, i: usize) -> bool {
    requires i < v.len();
    ensures v[i] == Option<Box<T>>::None implies result == false;
    ensures v[i] != Option<Box<T>>::None implies result == true;
}

fn borrowed_vectors::is_full<T>(r: &Option<Box<T>>) -> bool {
    ensures *r == Option<Box<T>>::None implies result == false;
    ensures *r != Option<Box<T>>::None implies result == true;
}

// The shared loan must end before the mutable one starts.
fn borrowed_vectors::shared_then_mut<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == Option<Box<T>>::None;
}

// Transfer both payloads without copying either one.
fn borrowed_vectors::exchange<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: Option<Box<T>>) -> Option<Box<T>> {
    requires i < v.len();
    ensures v[i] == x;
    ensures result == old(v[i]);
    ensures v.len() == old(v.len());
} by {
    step_until(statement(0).call(0).entry);
    let { result: ptr } = step();
    have *ptr == old(v[i]);
    step_until(statement(1).call(0).entry);
    have slot == ptr;
    have *slot == *ptr;
    step_until(function.exit);
}

// A call can preserve a separate T of unknown size.
fn borrowed_vectors::held<T>(_p: &mut T, o: &mut Option<u32>) {
    owns *_p;
    owns *o;
    ensures *_p == old(*_p);
} by {
    step_until(statement(0).call(0).entry);
    have separate(memory((_p as (uint8*))[0..sizeof(T)]), memory(*o));
    step_until(function.exit);
    have *_p == at(statement(0).call(0).entry, *_p);
    have *_p == old(*_p);
}

// Changing the pointee keeps the same box in the selected cell.
fn borrowed_vectors::write_box(v: &mut Vec<Box<u32>>, i: usize, x: u32) -> u32 {
    requires i < v.len();
    ensures result == x;
    ensures v[i] == old(v[i]);
} by {
    step_until(statement(1).entry);
    have *slot == old(v[i]);
    unfold(Box<u32>(*slot));
    have separate(memory(*slot), memory(**slot));
    step_until(statement(1).region(2).entry);
    step();
    have separate(statement(1).region(2).footprint, memory(*slot));
    have *slot == at(statement(1).entry, *slot);
    have **slot == x;
    step_until(call(1).entry);
    fold(Box<u32>(*slot));
    step_until(function.exit);
}

// Assignment drops the old payload, including its box, when present.
fn borrowed_vectors::overwrite<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: Option<Box<T>>) {
    requires i < v.len();
    requires forall (q: Option<Box<T>>) { v[i] == q implies Destruct::ready<Option<Box<T>>>(q) };
    ensures v[i] == x;
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).entry);
    have *slot == old(v[i]);
    match *slot {
        Option::Some(b) => {
            unfold(Option<Box<T>>(*slot));
            unfold(Box<T>(b));
            have old(v[i]) == Option<Box<T>>::Some(b);
            instantiate(forall (q: Option<Box<T>>) { old(v[i]) == q implies old(Destruct::ready<Option<Box<T>>>(q)) }, Option<Box<T>>::Some(b));
            have separate(memory(*v), memory((b as (uint8*))[0..sizeof(T)]));
            have separate(memory(*slot), memory((b as (uint8*))[0..sizeof(T)]));
            have *b == old(*b);
            have *slot == Option<Box<T>>::Some(b);
            step_until(function.exit);
        },
        Option::None => {
            unfold(Option<Box<T>>(*slot));
            step_until(function.exit);
        },
    }
}

// Even a discarded reference must give back an arbitrary element intact.
fn borrowed_vectors::retain<T>(v: &mut Vec<T>, i: usize) {
    requires i < v.len();
    ensures v[i] == old(v[i]);
    ensures v.len() == old(v.len());
}

// Read the box through the shared slot without moving it out.
fn borrowed_vectors::get_box<C: Copy>(v: &Vec<Box<C>>, i: usize) -> C {
    requires i < v.len();
    ensures exists (p: Box<C>) { v[i] == p and result == *p };
} by {
    step_until(statement(1).entry);
    have *r == v[i];
    step_until(function.exit);
    have result == at(statement(1).entry, **r);
    have exists (p: Box<C>) { v[i] == p and result == *p } by {
        witness(at(statement(1).entry, *r));
    }
}

// A nested owner can be lent to a helper as a view.
fn borrowed_vectors::through_box(v: &Vec<Box<u32>>, i: usize) -> u32 {
    requires i < v.len();
    ensures forall (p: Box<u32>) { v[i] == p implies result == *p };
}

fn borrowed_vectors::read_box(r: &Box<u32>) -> u32 {
    views *r;
    views Box<u32>(*r);
    ensures result == **r;
}

// Read the payload without moving the optional box out of the vector.
fn borrowed_vectors::pick<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, fallback: C) -> C {
    requires i < v.len();
    ensures v[i] == old(v[i]);
    ensures match old(v[i]) { Option::Some(b) => (result == old(*b)), Option::None => (result == fallback) };
} by {
    step_until(statement(1).entry);
    have *slot == v[i];
    match *slot {
        Option::None => {
            step_until(function.exit);
        },
        Option::Some(p) => {
            have *slot == Option<Box<C>>::Some(p);
            observe(element_view<Vec<Option<Box<C>>>, Option<Box<C>>>(slot, *v));
            observe(Option<Box<C>>(*slot));
            observe(Box<C>(p));
            have v[i] == Option<Box<C>>::Some(p);
            have viewable(memory((p as (uint8*))[0..sizeof(C)]));
            step_until(function.exit);
            have result == old(*p);
        },
    }
}

// The shared element lends its type resources to a generic callee.
fn borrowed_vectors::borrow_any<T>(v: &Vec<T>, i: usize) {
    requires i < v.len();
    ensures v[i] == old(v[i]);
}

fn borrowed_vectors::look<T>(_slot: &T) {
    views *_slot;
    views T(*_slot);
}

// Retain a direct reborrow while moving a second argument into the call.
fn borrowed_vectors::replace_with<T>(v: &mut Vec<Option<Box<T>>>, i: usize, value: T) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] != Option<Box<T>>::None;
}

fn borrowed_vectors::replace_slot<T>(slot: &mut Option<Box<T>>, value: T) -> Option<Box<T>> {
    owns *slot;
    consumes Option<Box<T>>(*slot);
    consumes T(value);
    produces Option<Box<T>>(*slot);
    produces Option<Box<T>>(result);
    ensures result == old(*slot);
    ensures *slot != Option<Box<T>>::None;
}

// Move an arbitrary owner through a directly borrowed slot.
fn borrowed_vectors::store_any<T>(v: &mut Vec<T>, i: usize, x: T) {
    requires i < v.len();
    requires Destruct::ready<T>(v[i]);
    ensures v[i] == x;
}

fn borrowed_vectors::store<T>(slot: &mut T, x: T) {
    requires Destruct::ready<T>(*slot);
    owns *slot;
    consumes T(*slot);
    consumes T(x);
    produces T(*slot);
    ensures *slot == x;
}

// Bind the result of indexing directly in an if-let scrutinee.
fn borrowed_vectors::inline_read<C: Copy>(v: &Vec<Option<Box<C>>>, i: usize, other: C) -> C {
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

// In the None arm, Rust drops x instead. Neither case requires Copy.
fn borrowed_vectors::update<T>(v: &mut Vec<Option<Box<T>>>, i: usize, x: T) {
    requires i < v.len();
    requires forall (q: Option<Box<T>>) { v[i] == q implies Destruct::ready<Option<Box<T>>>(q) };
    requires v[i] == Option<Box<T>>::None implies Destruct::ready<T>(x);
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

// For a named loan with a scalar payload, also spell the final match rewrite.
fn borrowed_vectors::assign(v: &mut Vec<Option<Box<u32>>>, i: usize, x: u32) {
    requires i < v.len();
    ensures v[i] == old(v[i]);
    ensures match v[i] { Option::Some(b) => (*b == x), Option::None => true };
} by {
    step_until(statement(1).entry);
    have *slot == old(v[i]);
    match *slot {
        Option::None => {
            step_until(function.exit);
        },
        Option::Some(p) => {
            unfold(Option<Box<u32>>(*slot));
            unfold(Box<u32>(p));
            have separate(memory(*p), memory(*slot));
            step_until(call(1).entry);
            // The store writes the payload, leaving the slot intact.
            have separate(statement(1).statement(0).region(2).footprint, memory(*slot));
            have *slot == at(statement(1).statement(0).region(2).entry, *slot);
            // Returning the loan cannot overwrite the payload.
            have separate(memory(*v), memory(*p));
            fold(Box<u32>(p));
            fold(Option<Box<u32>>(*slot));
            step_until(function.exit);
            have v[i] == Option<Box<u32>>::Some(p);
            have *p == x;
            have match v[i] { Option::Some(b) => (*b == x), Option::None => true } by {
                rewrite(v[i], Option<Box<u32>>::Some(p));
                close();
            }
        },
    }
}

// The shared cell keeps the borrowed row live.
fn borrowed_vectors::read_cell<C: Copy>(v: &Vec<Vec<C>>, i: usize, j: usize) -> C {
    requires i < v.len();
    requires j < vec::len(v[i]);
    ensures result == vec::get(v[i], j);
}

// Both arms release the cell before returning the row.
fn borrowed_vectors::edit_cell<C: Copy>(v: &mut Vec<Vec<C>>, i: usize, j: usize, x: C, change: bool) {
    requires i < v.len();
    requires j < vec::len(v[i]);
    ensures change implies vec::get(v[i], j) == x;
    ensures change == false implies vec::get(v[i], j) == old(vec::get(v[i], j));
}

// Both readers, even when i == j, must finish before take.
fn borrowed_vectors::pair<T>(v: &mut Vec<Option<Box<T>>>, i: usize, j: usize) -> Option<Box<T>> {
    requires i < v.len();
    requires j < v.len();
    ensures old(v[j]) != Option<Box<T>>::None implies result == old(v[i]);
    ensures old(v[j]) == Option<Box<T>>::None implies result == Option<Box<T>>::None;
    ensures old(v[j]) != Option<Box<T>>::None implies v[i] == Option<Box<T>>::None;
    ensures old(v[j]) == Option<Box<T>>::None implies v[i] == old(v[i]);
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

// Both possible bool bytes must survive the return of the slot.
fn borrowed_vectors::set_flag(v: &mut Vec<bool>, i: usize, b: bool) {
    requires i < v.len();
    ensures v[i] == b;
    ensures v.len() == old(v.len());
} by {
    step_until(function.exit);
    if b == true {
        have v[i] == true;
        have v[i] == b;
    } else {
        have v[i] == false;
        have v[i] == b;
    }
}

// The local reference named before is independent of the expiry contract's
// before parameter. Both shared loans end before the first mutable loan.
fn borrowed_vectors::replace_word(v: &mut Vec<Vec<u64>>, i: usize, j: usize, x: u64) -> u64 {
    requires i < v.len();
    requires j < vec::len(v[i]);
    ensures result == old(vec::get(v[i], j));
    ensures vec::get(v[i], j) == x;
    ensures vec::len(v[i]) == old(vec::len(v[i]));
    ensures v.len() == old(v.len());
}

// Keep the copied value across a write of unknown size to its original slot.
fn borrowed_vectors::replace_copy<C: Copy>(v: &mut Vec<C>, i: usize, b: C) -> C {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v[i] == b;
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
}

// Instantiate the write at a type that owns a separate allocation.
fn borrowed_vectors::update_boxed(v: &mut Vec<Option<Box<Box<u32>>>>, i: usize, x: Box<u32>) {
    consumes Box<u32>(x);
    requires i < v.len();
    ensures v.len() == old(v.len());
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
    ensures match v[i] { Option::Some(b) => (*b == x), Option::None => true };
    ensures v[i] == old(v[i]);
} by {
    unfold(Box<u32>(x));
    have separate(memory(*v), memory(*x));
    fold(Box<u32>(x));
    step_until(function.exit);
    // The returned buffer owner names the header at the call's effect.
    // Releasing the caller's claim to x cannot change that header.
    have *v == at(call(0).effect, *v);
}

// A zero-sized record still has a type and a box in the Some arm.
fn borrowed_vectors::replace_marker(v: &mut Vec<Option<Box<borrowed_vectors::Marker>>>, i: usize, x: borrowed_vectors::Marker) -> borrowed_vectors::Marker {
    requires i < v.len();
    ensures v.len() == old(v.len());
    ensures v[i] == old(v[i]);
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
    ensures match old(v[i]) { Option::Some(b) => (result == old(*b)), Option::None => (result == x) };
    ensures match v[i] { Option::Some(b) => (*b == x), Option::None => true };
}

// The Some arm reads the second field through the borrowed box.
fn borrowed_vectors::read_right(v: &Vec<Option<Box<borrowed_vectors::Pair>>>, i: usize, fallback: u32) -> u32 {
    requires i < v.len();
    ensures match old(v[i]) { Option::Some(p) => (result == old(p.right)), Option::None => (result == fallback) };
} by {
    step_until(call(0).entry);
    let { result: slot } = step();
    have *slot == old(v[i]);
    match *slot {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            observe(element_view<Vec<Option<Box<borrowed_vectors::Pair>>>, Option<Box<borrowed_vectors::Pair>>>(slot, *v));
            observe(Option<Box<borrowed_vectors::Pair>>(*slot));
            observe(Box<borrowed_vectors::Pair>(p));
            step_until(function.exit);
        },
    }
}

fn borrowed_vectors::write_right(v: &mut Vec<Option<Box<borrowed_vectors::Pair>>>, i: usize, x: u32) {
    requires i < v.len();
    ensures v.len() == old(v.len());
    ensures v[i] == old(v[i]);
    ensures forall (k: usize) { k < v.len() and k != i implies v[k] == old(v[k]) };
    ensures match v[i] { Option::Some(p) => (p.right == x), Option::None => true };
    ensures match v[i] { Option::Some(p) => (p.left == old(p.left)), Option::None => true };
} by {
    step_until(call(0).entry);
    let { result: slot } = step();
    have *slot == old(v[i]);
    match old(v[i]) {
        Option::None => { step_until(function.exit); },
        Option::Some(p) => {
            unfold(Option<Box<borrowed_vectors::Pair>>(*slot));
            unfold(Box<borrowed_vectors::Pair>(p));
            // Exclude any trailing padding from each field's range.
            // Indexing may write the header and slot, both outside the left field.
            have separate(memory((&p.left)[0..1]), memory(*slot));
            have separate(memory((&p.left)[0..1]), memory(*v));
            have p.left == old(p.left);
            // Writing right leaves the box pointer in the slot intact.
            have separate(memory((&p.right)[0..1]), memory(*slot));
            have separate(memory((&p.right)[0..1]), memory(*v));
            step_until(call(1).entry);
            have separate(statement(0).statement(0).region(2).footprint, memory(*slot));
            have *slot == at(statement(0).statement(0).region(2).entry, *slot);
            have p.right == x;
            fold(Box<borrowed_vectors::Pair>(p));
            fold(Option<Box<borrowed_vectors::Pair>>(*slot));
            step_until(function.exit);
            have v[i] == Option<Box<borrowed_vectors::Pair>>::Some(p);
            have p.right == x;
            have p.left == old(p.left);
        },
    }
}
