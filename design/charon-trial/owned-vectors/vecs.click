import click::rust::vec;

verifying "vecs.rs";

theorem singleton_index(i: uint64) {
    requires i < 1u64;
    ensures i == 0u64;
}

fn owned_vectors::single<T>(x: T) -> Vec<T> {
    ensures result.len() == 1u64;
    ensures result[0u64] == x;
}

// The mutable slot is returned with the new vector owner. The prefix
// is unchanged, even when the vector grows its allocation.
fn owned_vectors::append<T>(v: &mut Vec<T>, x: T) {
    requires v.len() < 18446744073709551615u64;
    ensures v.len() == old(v.len()) + 1;
    ensures v[old(v.len())] == x;
    ensures forall (k: usize) { k < old(v.len()) implies v[k] == old(v[k]) };
}

fn owned_vectors::remove<T>(v: &mut Vec<T>) -> Option<T> {
    ensures old(v.len()) == 0u64 implies *v == old(*v);
    ensures old(v.len()) == 0u64 implies result == Option<T>::None;
    ensures 0u64 < old(v.len()) implies v.len() == old(v.len()) - 1;
    ensures 0u64 < old(v.len()) implies result == Option<T>::Some(old(v[v.len() - 1]));
    ensures forall (k: usize) { k < v.len() implies v[k] == old(v[k]) };
}

fn owned_vectors::last<T>(v: &mut Vec<T>) -> T {
    requires 0u64 < v.len();
    ensures v.len() == old(v.len()) - 1;
    ensures result == old(v[v.len() - 1]);
}

fn owned_vectors::length<T>(v: &Vec<T>) -> usize {
    ensures result == v.len();
}

fn owned_vectors::push_into<T>(v: Vec<T>, x: T) -> Vec<T> {
    requires v.len() < 18446744073709551615u64;
    ensures result.len() == v.len() + 1;
    ensures result[v.len()] == x;
}

fn owned_vectors::round_trip<T>(x: T) -> T {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    step_until(statement(2).call(0).entry);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == x;
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(statement(2).call(0).entry, v)) - 1;
    have statement(2).call(0).result == Option<T>::Some(vec::get(at(statement(2).call(0).entry, v), vec::len(v)));
    have vec::len(v) == 0u64;
    have statement(2).call(0).result == Option<T>::Some(x);
    have statement(2).call(0).result != Option<T>::None;
    step_until(function.exit);
}

// An empty slot is still an element. The three pops give Some(None),
// Some(x), then None. Use the prefix at index zero across both mutations.
fn owned_vectors::nested<T>(x: Option<Box<T>>) -> Option<Box<T>> {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let one = statement(2).call(0).entry;
    step_until(one);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == x;
    let two = statement(3).call(0).entry;
    step_until(two);
    have vec::len(v) == 2u64;
    have vec::get(v, 1u64) == Option<Box<T>>::None;
    instantiate(forall (k: usize) { k < vec::len(at(one, v)) implies vec::get(v, k) == vec::get(at(one, v), k) }, 0u64);
    have 0u64 < vec::len(at(one, v));
    have vec::get(v, 0u64) == vec::get(at(one, v), 0u64) by {
        apply(0u64 < vec::len(at(one, v)) implies vec::get(v, 0u64) == vec::get(at(one, v), 0u64));
    }
    have vec::get(v, 0u64) == x;
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(two, v)) - 1;
    have vec::len(v) == 1u64;
    have statement(3).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(two, v), vec::len(v)));
    have statement(3).call(0).result == Option<Option<Box<T>>>::Some(Option<Box<T>>::None);
    instantiate(forall (k: usize) { k < vec::len(v) implies vec::get(v, k) == vec::get(at(two, v), k) }, 0u64);
    have 0u64 < vec::len(v);
    have vec::get(v, 0u64) == vec::get(at(two, v), 0u64) by {
        apply(0u64 < vec::len(v) implies vec::get(v, 0u64) == vec::get(at(two, v), 0u64));
    }
    have vec::get(v, 0u64) == x;
    let last = statement(4).call(0).entry;
    step_until(last);
    have vacant == Option<Box<T>>::None;
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(last, v)) - 1;
    have vec::len(v) == 0u64;
    have statement(4).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(last, v), vec::len(v)));
    have statement(4).call(0).result == Option<Option<Box<T>>>::Some(x);
    step_until(statement(5).call(0).entry);
    have first == Option<Option<Box<T>>>::Some(x);
    have vec::len(v) == 0u64;
    step();
    have statement(5).call(0).result == Option<Option<Box<T>>>::None;
    step_until(function.exit);
}

// Retaining the address does not grant access after push. Unwrap both
// options to recover the owner, then open it to read the original value.
fn owned_vectors::boxed<T>(x: T) -> T {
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
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<T>>::Some(ptr);
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have vec::len(v) == 0u64;
    have statement(2).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(full, v), vec::len(v)));
    have statement(2).call(0).result == Option<Option<Box<T>>>::Some(Option<Box<T>>::Some(ptr));
    step_until(statement(2).call(2).entry);
    have statement(2).call(1).result == Option<Box<T>>::Some(ptr);
    step_until(statement(3).entry);
    have b == ptr;
    unfold(Box<T>(b));
    have *b == x;
    step_until(function.exit);
}

// The same ownership transfer through a pattern with two failed tests.
fn owned_vectors::pop_match<T>(x: T) -> T {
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
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<T>>::Some(ptr);
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have vec::len(v) == 0u64;
    have statement(2).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(full, v), vec::len(v)));
    have statement(2).call(0).result == Option<Option<Box<T>>>::Some(Option<Box<T>>::Some(ptr));
    unfold(Option<Option<Box<T>>>(statement(2).call(0).result));
    unfold(Option<Box<T>>(Option<Box<T>>::Some(ptr)));
    unfold(Box<T>(ptr));
    have *ptr == x;
    step_until(function.exit);
}

// The first box stays in the vector. Dropping that vector must leave
// the popped box and the resources of y available to the caller.
fn owned_vectors::owners<T>(x: T, y: T) -> T {
    requires Destruct::ready<T>(x);
    ensures result == y;
} by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let { result: left } = step();
    have *left == x;
    fold(Box<T>(left));
    step_until(statement(1).call(1).entry);
    fold(Option<Box<T>>(Option<Box<T>>::Some(left)));
    step_until(statement(2).call(0).entry);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<T>>::Some(left);
    let { result: right } = step();
    have *right == y;
    fold(Box<T>(right));
    step_until(statement(2).call(1).entry);
    fold(Option<Box<T>>(Option<Box<T>>::Some(right)));
    let full = statement(3).call(0).entry;
    step_until(full);
    have vec::len(v) == 2u64;
    have vec::get(v, 1u64) == Option<Box<T>>::Some(right);
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have vec::len(v) == 1u64;
    have statement(3).call(0).result == Option<Option<Box<T>>>::Some(vec::get(at(full, v), vec::len(v)));
    have statement(3).call(0).result == Option<Option<Box<T>>>::Some(Option<Box<T>>::Some(right));
    step_until(statement(3).call(2).entry);
    have statement(3).call(1).result == Option<Box<T>>::Some(right);
    step_until(statement(4).entry);
    have b == right;
    unfold(Box<T>(b));
    have *b == y;
    let push = statement(2).call(1).entry;
    instantiate(forall (k: usize) { k < vec::len(at(push, v)) implies vec::get(at(full, v), k) == vec::get(at(push, v), k) }, 0u64);
    have vec::get(at(full, v), 0u64) == vec::get(at(push, v), 0u64) by {
        apply(0u64 < vec::len(at(push, v)) implies vec::get(at(full, v), 0u64) == vec::get(at(push, v), 0u64));
    }
    instantiate(forall (k: usize) { k < vec::len(v) implies vec::get(v, k) == vec::get(at(full, v), k) }, 0u64);
    have vec::get(v, 0u64) == vec::get(at(full, v), 0u64) by {
        apply(0u64 < vec::len(v) implies vec::get(v, 0u64) == vec::get(at(full, v), 0u64));
    }
    have vec::get(v, 0u64) == Option<Box<T>>::Some(left);
    have forall (j: usize) { j < vec::len(v) implies Destruct::ready<Option<Box<T>>>(vec::get(v, j)) } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(v, j) == Option<Box<T>>::Some(left);
                rewrite(vec::get(v, j), Option<Box<T>>::Some(left));
                close();
            }
        }
    }
    step_until(function.exit);
}

// The vector's slot is disjoint from the box. The push moves x intact.
fn owned_vectors::discard<T>(x: Option<Box<T>>) {
    requires Destruct::ready<Option<Box<T>>>(x);
} by {
    step_until(statement(1).call(0).entry);
    match x {
        Option::Some(b) => {
            unfold(Option<Box<T>>(x));
            unfold(Box<T>(b));
            have separate(Vec<Option<Box<T>>>(v), memory((b as (uint8*))[0..sizeof(T)]));
            have separate(memory(v), memory((b as (uint8*))[0..sizeof(T)]));
            have separate(statement(0).region(3).footprint, memory((b as (uint8*))[0..sizeof(T)]));
            have *b == old(*b);
            fold(Box<T>(b));
            fold(Option<Box<T>>(x));
            step_until(call(Vec::drop<core::option::Option<Box<T>>>, 0).entry);
            have *b == at(statement(1).call(0).entry, *b);
            have Destruct::ready<T>(*b);
            have vec::len(v) == 1u64;
            have vec::get(v, 0u64) == Option<Box<T>>::Some(b);
            have forall (j: usize) { j < vec::len(v) implies Destruct::ready<Option<Box<T>>>(vec::get(v, j)) } by {
                intro() {
                    intro() {
                        apply(singleton_index(j));
                        have vec::get(v, j) == Option<Box<T>>::Some(b);
                        close();
                    }
                }
            }
            step_until(function.exit);
        },
        Option::None => {
            step_until(call(Vec::drop<core::option::Option<Box<T>>>, 0).entry);
            have vec::len(v) == 1u64;
            have vec::get(v, 0u64) == Option<Box<T>>::None;
            have forall (j: usize) { j < vec::len(v) implies Destruct::ready<Option<Box<T>>>(vec::get(v, j)) } by {
                intro() {
                    intro() {
                        apply(singleton_index(j));
                        have vec::get(v, j) == Option<Box<T>>::None;
                        close();
                    }
                }
            }
            step_until(function.exit);
        },
    }
}

fn owned_vectors::scalar(x: u32) -> u32 {
    ensures result == x;
}

// Instantiate ordinary generic functions at an owning element type.
fn owned_vectors::store<T>(x: Option<Box<T>>) -> Vec<Option<Box<T>>> {
    ensures result.len() == 1u64;
    ensures result[0u64] == x;
}

fn owned_vectors::pop_wrap(v: &mut Vec<Option<Box<u32>>>) -> Option<Option<Box<u32>>> {
    ensures old(v.len()) == 0u64 implies result == Option<Option<Box<u32>>>::None;
    ensures 0u64 < old(v.len()) implies v.len() == old(v.len()) - 1;
    ensures 0u64 < old(v.len()) implies result == Option<Option<Box<u32>>>::Some(old(v[v.len() - 1]));
}

fn owned_vectors::box_pop<T>(v: &mut Vec<Box<T>>) -> Box<T> {
    produces Box<T>(result);
    requires 0u64 < v.len();
    ensures v.len() == old(v.len()) - 1;
    ensures result == old(v[v.len() - 1]);
}

// A Copy value needs no element owner. Both pushes count, even at size zero.
fn owned_vectors::twice<C: Copy>(x: C) -> usize {
    ensures result == 2u64;
}

fn owned_vectors::marker(x: owned_vectors::Marker) -> usize {
    ensures result == 2u64;
}

// The payload of the inner box can itself own an allocation.
fn owned_vectors::wrap(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(0).entry);
    let { result: ptr } = step();
    have *ptr == x;
    fold(Box<u32>(ptr));
    step_until(statement(0).call(1).entry);
    let { result: out } = step();
    unfold(Box<u32>(out));
    have *out == x;
    step_until(function.exit);
}

fn owned_vectors::relay<T>(v: Vec<T>) -> Vec<T> {
    ensures result == v;
}

// The popped option can itself contain an opaque vector owner.
fn owned_vectors::double_vec<T>(x: Vec<T>) -> Vec<T> {
    ensures result == x;
} by {
    let full = statement(2).call(0).entry;
    step_until(full);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == x;
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have statement(2).call(0).result == Option<Vec<T>>::Some(vec::get(at(full, v), vec::len(v)));
    have vec::len(v) == 0u64;
    have statement(2).call(0).result == Option<Vec<T>>::Some(x);
    have statement(2).call(0).result != Option<Vec<T>>::None;
    step_until(function.exit);
}

// Rust borrows the receiver before the two inner calls. Show that the
// push leaves the source alone using the three resources handed to it.
fn owned_vectors::move_one<T>(from: &mut Vec<Option<Box<T>>>, into: &mut Vec<Option<Box<T>>>) {
    requires 0u64 < from.len();
    requires into.len() < 18446744073709551615u64;
    ensures from.len() == old(from.len()) - 1;
    ensures into.len() == old(into.len()) + 1;
    ensures into[old(into.len())] == old(from[from.len() - 1]);
} by {
    step_until(statement(0).call(0).entry);
    have 0u64 < vec::len(*from);
    step();
    have vec::len(*from) == vec::len(old(*from)) - 1;
    have statement(0).call(0).result == Option<Option<Box<T>>>::Some(vec::get(old(*from), vec::len(*from)));
    step_until(statement(0).call(2).entry);
    have statement(0).call(1).result == vec::get(old(*from), vec::len(*from));
    have vec::len(*into) == vec::len(old(*into));
    have separate(memory(*into), memory(*from));
    have separate(Vec<Option<Box<T>>>(*into), memory(*from));
    have separate(Option<Box<T>>(statement(0).call(1).result), memory(*from));
    step();
    have separate(statement(0).call(2).footprint, memory(*from));
    have *from == at(statement(0).call(2).entry, *from);
    have vec::len(*from) == vec::len(old(*from)) - 1;
    have vec::get(*into, vec::len(old(*into))) == statement(0).call(1).result;
    step_until(function.exit);
}

// The same contents in two distinct live owners. Dropping the first
// leaves the second available to the caller.
fn owned_vectors::same_contents<T>() -> Vec<Option<Box<T>>> {
    ensures result.len() == 1u64;
    ensures result[0u64] == Option<Box<T>>::None;
} by {
    step_until(statement(4).call(0).entry);
    have vec::len(left) == 1u64;
    have vec::get(left, 0u64) == Option<Box<T>>::None;
    have forall (j: usize) { j < vec::len(left) implies Destruct::ready<Option<Box<T>>>(vec::get(left, j)) } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(left, j) == Option<Box<T>>::None;
                close();
            }
        }
    }
    step_until(function.exit);
}
