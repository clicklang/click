import click::rust::vec;

verifying "vecs.rs";

fn vb::bump(v: Vec<Box<u32>>) -> Vec<Box<u32>> {
    requires v.len() == 1u64;
    ensures result.len() == 1u64;
    ensures result[0u64] == v[0u64];
} by {
    step_until(statement(0).call(0).entry);
    have 0u64 < vec::len(v);
    let { result: q } = step();
    apply(0u64 < vec::len(old(v)) implies vec::len(v) == vec::len(old(v)) - 1);
    have vec::len(v) == 0u64;
    apply(0u64 < vec::len(old(v)) implies q == Option<Box<u32>>::Some(vec::get(old(v), vec::len(v))));
    have q == Option<Box<u32>>::Some(vec::get(old(v), 0u64));
    have q != Option<Box<u32>>::None;
    step_until(statement(3).entry);
    have b == vec::get(old(v), 0u64);
    unfold(Box<u32>(b));
    step_until(statement(4).entry);
    fold(Box<u32>(b));
    step_until(statement(5).call(0).entry);
    have vec::len(w) == 0u64;
    step();
    have vec::len(w) == 1u64;
    have vec::get(w, 0u64) == vec::get(old(v), 0u64);
    step_until(function.exit);
}
fn vb::plain() -> u32 { ensures result == 5u32; } by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let { result: ptr } = step();
    have *ptr == 5u32;
    fold(Box<u32>(ptr));
    step_until(statement(2).call(0).entry);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == ptr;
    let full = statement(2).call(0).entry;
    step_until(full);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == ptr;
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have vec::len(v) == 0u64;
    have statement(2).call(0).result == Option<Box<u32>>::Some(vec::get(at(full, v), vec::len(v)));
    have statement(2).call(0).result == Option<Box<u32>>::Some(ptr);
    have statement(2).call(0).result != Option<Box<u32>>::None;
    step_until(statement(3).entry);
    have b == ptr;
    unfold(Box<u32>(b));
    have *b == 5u32;
    step_until(function.exit);
}
fn vb::go() -> u32 { ensures result == 5u32; } by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let { result: ptr } = step();
    have *ptr == 5u32;
    fold(Box<u32>(ptr));
    step_until(statement(2).call(0).entry);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == ptr;
    let full = statement(3).call(0).entry;
    step_until(full);
    have vec::len(w) == 1u64;
    have vec::get(w, 0u64) == ptr;
    have 0u64 < vec::len(w);
    step();
    have vec::len(w) == vec::len(at(full, w)) - 1;
    have vec::len(w) == 0u64;
    have statement(3).call(0).result == Option<Box<u32>>::Some(vec::get(at(full, w), vec::len(w)));
    have statement(3).call(0).result == Option<Box<u32>>::Some(ptr);
    have statement(3).call(0).result != Option<Box<u32>>::None;
    step_until(statement(4).entry);
    have b == ptr;
    unfold(Box<u32>(b));
    have *b == 5u32;
    step_until(function.exit);
}
fn vb::beside(v: Vec<u32>, d: &[u32], i: usize) -> u32 {
    requires i < d.len();
    ensures result == old(d[i]);
}
fn vb::inner(d: &[u32]) -> u32 {
    requires 0u64 < d.len();
    ensures result == old(d[0u64]);
}
fn vb::wide(v: Vec<u32>, d: &[u64], i: usize) -> u64 {
    requires i < d.len();
    ensures result == old(d[i]);
}
fn vb::array(v: Vec<u32>, d: &[u32; 4], i: usize) -> u32 {
    requires i < 4u64;
    ensures result == old(d[i]);
}
fn vb::maybe(d: &u32, x: Option<Vec<u32>>) -> u32 {
    ensures result == old(*d);
}
fn vb::either<T>(d: &u32, x: Option<T>) -> u32 {
    requires Destruct::ready<Option<T>>(x);
    ensures result == old(*d);
}
fn vb::arm<T>(d: &[u32], x: Option<T>) -> u32 {
    requires 1u64 < d.len();
    requires Destruct::ready<Option<T>>(x);
    ensures result == old(d[1u64]);
}
fn vb::popped(d: &[u64], i: usize, v: Vec<u32>) -> u64 {
    requires i < d.len();
    ensures result == old(d[i]);
}

fn vb::boxed<T>(a: T, x: T) -> T {
    requires Destruct::ready<T>(a);
    produces T(result);
    ensures result == x;
}

fn vb::poke(x: &mut Option<Box<u32>>) {
    ensures *x == old(*x);
} by {
    match *x {
        Option::None => {
            step_until(function.exit);
        },
        Option::Some(c) => {
            unfold(Option<Box<u32>>(*x));
            unfold(Box<u32>(c));
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            step();
            fold(Box<u32>(c));
            fold(Option<Box<u32>>(*x));
            step_until(function.exit);
        },
    }
}

fn vb::set(v: &mut Vec<Option<Box<u32>>>) {
    requires v.len() == 1u64;
    ensures v.len() == 1u64;
    ensures v[0u64] == old(v[0u64]);
} by {
    step_until(statement(1).call(0).entry);
    have 0u64 < vec::remaining_mut(it);
    step();
    match statement(1).call(0).result {
        Option::None => {
            step_until(function.exit);
        },
        Option::Some(q) => {
            unfold(write_item<Option<Box<u32>>>(statement(1).call(0).result));
            unfold(write_slot<Option<Box<u32>>>(q));
            have *q == old(v[0u64]);
            step_until(statement(1).statement(0).call(0).entry);
            have *v == old(*v);
            have separate(memory(*v), memory(*q));
            step();
            have *q == old(v[0u64]);
            have *v == old(*v);
            fold(write_slot<Option<Box<u32>>>(q));
            fold(write_item<Option<Box<u32>>>(statement(1).call(0).result));
            step();
            have *v == vec::set(old(*v), 0u64, old(v[0u64]));
            apply(vec::get_set_same(old(*v), 0u64, old(v[0u64])));
            have v[0u64] == old(v[0u64]);
            step_until(function.exit);
        },
    }
}

fn vb::visited() -> u32 {
    ensures result == 5u32;
} by {
    step_until(statement(1).call(0).entry);
    have v == statement(0).call(0).result;
    have vec::len(v) == 0u64;
    let { result: ptr } = step();
    have *ptr == 5u32;
    fold(Box<u32>(ptr));
    fold(Option<Box<u32>>(Option<Box<u32>>::Some(ptr)));
    step_until(statement(2).call(0).entry);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<u32>>::Some(ptr);
    let full = statement(3).call(0).entry;
    step_until(full);
    have vec::len(v) == 1u64;
    have vec::get(v, 0u64) == Option<Box<u32>>::Some(ptr);
    have 0u64 < vec::len(v);
    step();
    have vec::len(v) == vec::len(at(full, v)) - 1;
    have vec::len(v) == 0u64;
    have statement(3).call(0).result == Option<Option<Box<u32>>>::Some(vec::get(at(full, v), vec::len(v)));
    have statement(3).call(0).result == Option<Option<Box<u32>>>::Some(Option<Box<u32>>::Some(ptr));
    have statement(3).call(0).result != Option<Option<Box<u32>>>::None;
    step_until(statement(3).call(2).entry);
    have statement(3).call(1).result == Option<Box<u32>>::Some(ptr);
    have statement(3).call(1).result != Option<Box<u32>>::None;
    step_until(statement(4).entry);
    have b == ptr;
    unfold(Box<u32>(b));
    have *b == 5u32;
    step_until(function.exit);
}
