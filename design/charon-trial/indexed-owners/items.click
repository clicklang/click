import click::rust::deque;
import click::rust::vec;
import click::integer;
verifying "items.rs";

// Moving through an unbounded parameter preserves the whole deque,
// including the owners of its live payloads.
fn indexed_owners::pass<T>(x: T) -> T {
    ensures result == x;
}

fn indexed_owners::relay<T>(q: VecDeque<Option<Box<T>>>) -> VecDeque<Option<Box<T>>> {
    ensures result == q;
}

// Inserting at the back keeps the existing first slot, even if it
// contains None. Removing it moves exactly that payload to the caller.
fn indexed_owners::cycle<T>(x: Option<Box<T>>) -> Option<Option<Box<T>>> {
    ensures result == Option<Option<Box<T>>>::Some(x);
} by {
    step_until(statement(1).call(0).entry);
    have deque::count(q) == 0u64;
    let one = statement(2).call(0).entry;
    step_until(one);
    have deque::count(q) == 1u64;
    have deque::item(q, 0u64) == x;
    let two = statement(3).call(0).entry;
    step_until(two);
    have deque::count(q) == 2u64;
    instantiate(forall (k: usize) { k < deque::count(at(one, q)) implies deque::item(q, k) == deque::item(at(one, q), k) }, 0u64);
    have 0u64 < deque::count(at(one, q));
    have deque::item(q, 0u64) == deque::item(at(one, q), 0u64) by {
        apply(0u64 < deque::count(at(one, q)) implies deque::item(q, 0u64) == deque::item(at(one, q), 0u64));
    }
    have deque::item(q, 0u64) == x;
    have 0u64 < deque::count(q);
    step();
    have statement(3).call(0).result == Option<Option<Box<T>>>::Some(deque::item(at(two, q), 0u64));
    have deque::count(q) == 1u64;
    have deque::item(at(two, q), 1u64) == Option<Box<T>>::None;
    instantiate(forall (k: usize) { k < deque::count(q) implies deque::item(q, k) == deque::item(at(two, q), k + 1) }, 0u64);
    have deque::item(q, 0u64) == deque::item(at(two, q), 0u64 + 1) by {
        apply(0u64 < deque::count(q) implies deque::item(q, 0u64) == deque::item(at(two, q), 0u64 + 1));
    }
    have deque::item(q, 0u64) == Option<Box<T>>::None;
    have forall (j: usize) { j < deque::count(q) implies Destruct::ready<Option<Box<T>>>(deque::item(q, j)) } by {
        intro() {
            intro() {
                have j == 0u64;
                have deque::item(q, j) == Option<Box<T>>::None;
                close();
            }
        }
    }
    step_until(function.exit);
}

fn indexed_owners::back_round_trip<T>(x: T) -> Option<T> {
    ensures result == Option<T>::Some(x);
} by {
    let full = statement(2).call(0).entry;
    step_until(full);
    have deque::count(q) == 1u64;
    have deque::item(q, 0u64) == x;
    have 0u64 < deque::count(q);
    step();
    have deque::count(q) == deque::count(at(full, q)) - 1;
    have deque::count(q) == 0u64;
    have statement(2).call(0).result == Option<T>::Some(deque::item(at(full, q), deque::count(q)));
    step_until(function.exit);
}

// These owners have different models. Only the value and its resource
// cross from the front of the deque to the back of the vector.
fn indexed_owners::move_front<T>(q: &mut VecDeque<T>, v: &mut Vec<T>) {
    requires 0u64 < q.len();
    requires v.len() < 18446744073709551615u64;
    ensures q.len() == old(q.len()) - 1;
    ensures v.len() == old(v.len()) + 1;
    ensures v[old(v.len())] == old(q[0u64]);
} by {
    have separate(memory(*q), memory(*v));
    step_until(statement(0).call(0).entry);
    step();
    have statement(0).call(0).result == Option<T>::Some(old(q[0u64]));
    have statement(0).call(0).result != Option<T>::None;
    let before = statement(1).call(0).entry;
    step_until(before);
    have q.len() == old(q.len()) - 1;
    have x == old(q[0u64]);
    have *v == old(*v);
    step();
    have separate(memory(*q), statement(1).call(0).footprint);
    have *q == at(before, *q);
    step_until(function.exit);
}

theorem middle_fits(n: uint64) {
    requires 0u64 < n;
    ensures ((n / 2u64) as uint64) < n by {
        apply(integer::quotient_remainder(n, 2u64));
    }
}

fn indexed_owners::middle<T>(q: &VecDeque<T>) -> &T {
    requires 0u64 < q.len();
    ensures *result == q[q.len() / 2u64];
} by {
    apply(middle_fits(q.len()));
}

fn indexed_owners::middle_mut<T>(q: &mut VecDeque<T>) -> &mut T {
    requires 0u64 < q.len();
    ensures *result == old(q[q.len() / 2u64]);
} by {
    apply(middle_fits(q.len()));
}

fn indexed_owners::occupied<T>(q: &VecDeque<Option<Box<T>>>) -> bool {
    requires 0u64 < q.len();
    ensures q[q.len() / 2u64] == Option<Box<T>>::None implies result == false;
    ensures q[q.len() / 2u64] != Option<Box<T>>::None implies result == true;
}

fn indexed_owners::take_middle<T>(q: &mut VecDeque<Option<Box<T>>>) -> Option<Box<T>> {
    requires 0u64 < q.len();
    ensures result == old(q[q.len() / 2u64]);
    ensures q[old(q.len()) / 2u64] == Option<Box<T>>::None;
    ensures q.len() == old(q.len());
} by {
    step_until(call(indexed_owners::middle_mut<core::option::Option<Box<T>>>, 0).entry);
    let { result: slot } = step();
    have *slot == old(q[q.len() / 2u64]);
}

// One checked consuming destructor serves both collection orders.
impl<T> Drop for indexed_owners::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != indexed_owners::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { *self == indexed_owners::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
        ensures forall (p: Box<T>) { *self == indexed_owners::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
        ensures *self == old(*self);
    } by {
        match *self {
            indexed_owners::Cleanup::Ready(b) => { step_until(function.exit); },
            indexed_owners::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

impl<T> Destruct for indexed_owners::Cleanup<T> {
    fn drop_glue(self) {
        requires self != indexed_owners::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { self == indexed_owners::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
    } by {
        step_until(call(indexed_owners::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            indexed_owners::Cleanup::Ready(b) => {
                unfold(indexed_owners::Cleanup<T>(self));
                unfold(Box<T>(b));
                instantiate(forall (p: Box<T>) { self == indexed_owners::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) }, b);
                have Destruct::ready<T>(*b);
                step_until(function.exit);
            },
            indexed_owners::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

fn indexed_owners::rows<T>(q: VecDeque<Option<Vec<indexed_owners::Cleanup<T>>>>) {
    requires forall (j: usize) { j < deque::count(q) implies forall (k: usize) { forall (z: Box<T>) {
        match deque::item(q, j) {
            Option::None => true,
            Option::Some(row) => (k < vec::len(row) implies
                vec::get(row, k) != indexed_owners::Cleanup<T>::Pending and
                (vec::get(row, k) == indexed_owners::Cleanup<T>::Ready(z) implies Destruct::ready<T>(*z))),
        }
    } } };
} by {
    step_until(function.exit);
}

fn indexed_owners::columns<T>(v: Vec<Option<VecDeque<indexed_owners::Cleanup<T>>>>) {
    requires forall (j: usize) { j < vec::len(v) implies forall (k: usize) { forall (z: Box<T>) {
        match vec::get(v, j) {
            Option::None => true,
            Option::Some(column) => (k < deque::count(column) implies
                deque::item(column, k) != indexed_owners::Cleanup<T>::Pending and
                (deque::item(column, k) == indexed_owners::Cleanup<T>::Ready(z) implies Destruct::ready<T>(*z))),
        }
    } } };
} by {
    step_until(function.exit);
}
