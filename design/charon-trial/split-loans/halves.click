import click::rust::vec;
verifying "halves.rs";

// Folding and reopening this wrapper moves the existing owner along
// the equality between the pre-swap value and its new slot.
resource payload<T>(x: T) { owns T(x); }

fn halves::exchange<T>(v: &mut Vec<T>, mid: usize, i: usize, j: usize) {
    requires mid <= v.len();
    requires i < mid;
    requires j < v.len() - mid;
    ensures *v == vec::set(vec::set(old(*v), mid + j, old(v[i])), i, vec::get(old(*v), mid + j));
    ensures v.len() == old(v.len());
} by {
    step_until(statement(1).call(0).entry);
    let { result: a } = step();
    step_until(statement(1).call(1).entry);
    let { result: b } = step();
    step_until(statement(1).call(2).entry);
    have separate(memory(*v), memory((a as (uint8*))[0..sizeof(T)]));
    have separate(memory((b as (uint8*))[0..sizeof(T)]), memory((a as (uint8*))[0..sizeof(T)]));
    have separate(statement(1).call(1).footprint, memory((a as (uint8*))[0..sizeof(T)]));
    have *a == at(statement(1).call(1).entry, *a);
    have *a == at(statement(1).call(0).effect, *a);
    step();
    have *b == at(statement(1).call(0).effect, *a);
    have *a == at(statement(1).call(1).effect, *b);
    fold(payload<T>(*b));
    unfold(payload<T>(*b));
    // Returning b writes the header and leaves a intact.
    step_until(statement(1).call(3).entry);
    step();
    have separate(statement(1).call(3).footprint, memory((a as (uint8*))[0..sizeof(T)]));
    have *a == at(statement(1).call(3).entry, *a);
    fold(payload<T>(*a));
    unfold(payload<T>(*a));
    step_until(function.exit);
}

fn halves::swap_ends<T>(v: &mut Vec<Option<Box<T>>>) {
    ensures old(v.len()) < 2u64 implies *v == old(*v);
    ensures 2u64 <= old(v.len()) implies *v == vec::set(
        vec::set(old(*v), old(v.len()) - 1, old(v[0u64])),
        0u64, vec::get(old(*v), old(v.len()) - 1));
    ensures v.len() == old(v.len());
} by {
    if 2u64 <= old(v.len()) {
        step_until(statement(0).statement(2).call(0).entry);
        let { result: a } = step();
        step_until(statement(0).statement(2).call(1).entry);
        let { result: b } = step();
        step_until(statement(0).statement(2).call(2).entry);
        have separate(memory(*v), memory(*a));
        have separate(memory(*b), memory(*a));
        have *a == at(statement(0).statement(2).call(1).entry, *a);
        have *a == at(statement(0).statement(2).call(0).effect, *a);
        step();
        have *b == at(statement(0).statement(2).call(0).effect, *a);
        have *a == at(statement(0).statement(2).call(1).effect, *b);
        fold(payload<Option<Box<T>>>(*b));
        unfold(payload<Option<Box<T>>>(*b));
        step_until(statement(0).statement(2).call(3).entry);
        step();
        have *a == at(statement(0).statement(2).call(3).entry, *a);
        fold(payload<Option<Box<T>>>(*a));
        unfold(payload<Option<Box<T>>>(*a));
        step_until(function.exit);
    } else {
        step_until(function.exit);
    }
}

fn halves::inspect<T>(v: &Vec<Option<Box<T>>>, mid: usize) -> bool {
    requires 0u64 < mid;
    requires mid < v.len();
    ensures v[0u64] == Option<Box<T>>::None implies result == false;
    ensures v[mid] == Option<Box<T>>::None implies result == false;
    ensures v[0u64] != Option<Box<T>>::None and v[mid] != Option<Box<T>>::None implies result == true;
}
