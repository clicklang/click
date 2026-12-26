import click::rust::vec;

verifying "slots.rs";

fn removal::pop<T>(v: &mut Vec<T>) -> Option<T> {
    ensures old(v.len()) == 0u64 implies *v == old(*v);
    ensures old(v.len()) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < old(v.len()) implies v.len() == old(v.len()) - 1;
    ensures 0u64 < old(v.len()) implies result == Option<T>::Some(old(v[v.len() - 1]));
    ensures forall (k: usize) { k < v.len() implies v[k] == old(v[k]) };
}

fn removal::remove<T>(v: &mut Vec<T>, i: usize) -> T {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v.len() == old(v.len()) - 1;
    ensures forall (k: usize) { k < i implies v[k] == old(v[k]) };
    ensures forall (k: usize) { i <= k and k < v.len() implies v[k] == old(v[k + 1]) };
}

// A successful pop can return Some(None). Only an empty vector returns None.
fn removal::pop_slot<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Option<Box<T>>> {
    ensures old(v.len()) == 0u64 implies result == Option<Option<Box<T>>>::None;
    ensures 0u64 < old(v.len()) implies result == Option<Option<Box<T>>>::Some(old(v[v.len() - 1]));
    ensures 0u64 < old(v.len()) implies v.len() == old(v.len()) - 1;
}

fn removal::remove_slot<T>(v: &mut Vec<Option<Box<T>>>, i: usize) -> Option<Box<T>> {
    requires i < v.len();
    ensures result == old(v[i]);
    ensures v.len() == old(v.len()) - 1;
    ensures forall (k: usize) { k < i implies v[k] == old(v[k]) };
    ensures forall (k: usize) { i <= k and k < v.len() implies v[k] == old(v[k + 1]) };
}

// Removing the middle shifts the last element down. Pop returns that
// element while the first remains in the vector and the middle is dropped.
fn removal::middle<T>(v: &mut Vec<Option<Box<T>>>) -> Option<Box<T>> {
    requires v.len() == 3u64;
    ensures result == old(v[2u64]);
    ensures v.len() == 1u64;
    ensures v[0u64] == old(v[0u64]);
} by {
    let two = statement(1).call(0).entry;
    step_until(two);
    have vec::len(*v) == 2u64;
    instantiate(forall (k: usize) { k < 1u64 implies vec::get(*v, k) == vec::get(old(*v), k) }, 0u64);
    have vec::get(*v, 0u64) == vec::get(old(*v), 0u64) by {
        apply(0u64 < 1u64 implies vec::get(*v, 0u64) == vec::get(old(*v), 0u64));
    }
    instantiate(forall (k: usize) { 1u64 <= k and k < vec::len(*v) implies vec::get(*v, k) == vec::get(old(*v), k + 1) }, 1u64);
    have 1u64 < vec::len(*v);
    have vec::get(*v, 1u64) == vec::get(old(*v), 1u64 + 1) by {
        apply(1u64 <= 1u64 and 1u64 < vec::len(*v) implies vec::get(*v, 1u64) == vec::get(old(*v), 1u64 + 1));
    }
    have vec::get(*v, 1u64) == vec::get(old(*v), 2u64);
    have 0u64 < vec::len(*v);
    step();
    have vec::len(*v) == vec::len(at(two, *v)) - 1;
    have vec::len(*v) == 1u64;
    have statement(1).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(two, *v), vec::len(*v)));
    have statement(1).call(0).result == Option<Option<Box<T>>>::Some(vec::get(old(*v), 2u64));
    instantiate(forall (k: usize) { k < vec::len(*v) implies vec::get(*v, k) == vec::get(at(two, *v), k) }, 0u64);
    have 0u64 < vec::len(*v);
    have vec::get(*v, 0u64) == vec::get(at(two, *v), 0u64) by {
        apply(0u64 < vec::len(*v) implies vec::get(*v, 0u64) == vec::get(at(two, *v), 0u64));
    }
    have vec::get(*v, 0u64) == vec::get(old(*v), 0u64);
    // The implicit tail splits the drop of the removed option.
}

fn removal::recover<T>(x: T) -> T {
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
    let one = statement(2).call(0).entry;
    step_until(one);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<T>>::Some(ptr);
    step_until(statement(3).call(0).entry);
    have vec::len(v) == 2u64;
    instantiate(forall (k: usize) { k < vec::len(at(one, v)) implies vec::get(v, k) == vec::get(at(one, v), k) }, 0u64);
    have vec::get(v, 0u64) == vec::get(at(one, v), 0u64) by {
        apply(0u64 < vec::len(at(one, v)) implies vec::get(v, 0u64) == vec::get(at(one, v), 0u64));
    }
    have vec::get(v, 0u64) == Option<Box<T>>::Some(ptr);
    step();
    have statement(3).call(0).result == Option<Box<T>>::Some(ptr);
    step_until(statement(4).entry);
    have b == ptr;
    unfold(Box<T>(b));
    have *b == x;
    step_until(function.exit);
}
