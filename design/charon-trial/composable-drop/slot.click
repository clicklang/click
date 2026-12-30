import click::rust::vec;

verifying "slot.rs";

// Every index in a one-element row or batch is zero.
theorem singleton_index(i: uint64) {
    requires i < 1u64;
    ensures i == 0u64;
}

impl<T> Drop for composable_drop::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != composable_drop::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { *self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
        ensures forall (p: Box<T>) { *self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
        ensures *self == old(*self);
    } by {
        match *self {
            composable_drop::Cleanup::Value(b) => { step_until(function.exit); },
            composable_drop::Cleanup::Counter(n) => {
                unfold(composable_drop::Cleanup<T>(*self));
                unfold(Box<u32>(n));
                have separate(memory(*self), memory(*n));
                step_until(function.exit);
                have *n == 0u32;
                have separate(statement(0).statement(1).footprint, memory(*self));
                have *self == old(*self);
                have *self == composable_drop::Cleanup<T>::Counter(n);
            },
            composable_drop::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

impl<T> Destruct for composable_drop::Cleanup<T> {
    fn drop_glue(self) {
        requires self != composable_drop::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
    } by {
        step_until(call(composable_drop::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            composable_drop::Cleanup::Value(b) => {
                unfold(composable_drop::Cleanup<T>(self));
                unfold(Box<T>(b));
                instantiate(forall (p: Box<T>) { self == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }, b);
                step_until(function.exit);
            },
            composable_drop::Cleanup::Counter(n) => {
                unfold(composable_drop::Cleanup<T>(self));
                unfold(Box<u32>(n));
                step_until(function.exit);
            },
            composable_drop::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

// Scope exit drops the payload only when the option is inhabited.
fn composable_drop::optional<T>(a: Option<composable_drop::Cleanup<T>>) {
    requires forall (p: Box<T>) { a == Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Value(p)) implies
        Destruct::ready<T>(*p) };
    requires a != Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Pending);
} by {
    match a {
        Option::Some(x) => {
            have x != composable_drop::Cleanup<T>::Pending by {
                if x == composable_drop::Cleanup<T>::Pending {
                    have a == Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Pending);
                    have false;
                } else { close(); }
            }
            have forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
                intro() {
                    intro() {
                        have a == Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Value(p));
                        instantiate(forall (q: Box<T>) { a == Option<composable_drop::Cleanup<T>>::Some(composable_drop::Cleanup<T>::Value(q)) implies
                            Destruct::ready<T>(*q) }, p);
                        close();
                    }
                }
            }
            unfold(Option<composable_drop::Cleanup<T>>(a));
            step_until(function.exit);
        },
        Option::None => {
            unfold(Option<composable_drop::Cleanup<T>>(a));
            step_until(function.exit);
        },
    }
}

fn composable_drop::parcel<U>(x: composable_drop::Cleanup<U>) {
    requires forall (p: Box<U>) { x == composable_drop::Cleanup<U>::Value(p) implies Destruct::ready<U>(*p) };
    requires x != composable_drop::Cleanup<U>::Pending;
} by {
    step_until(function.exit);
}

fn composable_drop::batch<U>(a: Vec<composable_drop::Cleanup<U>>) {
    requires forall (j: usize) { j < vec::len(a) implies Destruct::ready<composable_drop::Cleanup<U>>(vec::get(a, j)) };
} by {
    step_until(function.exit);
}

fn composable_drop::wrapped(a: Vec<composable_drop::Cleanup<u32>>) {
    requires forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<u32>::Pending };
} by {
    step_until(function.exit);
}

// Before push the folded owner still exposes a view of its active box.
// Keep its separation from the vector slot when the owner moves.
fn composable_drop::singleton<T>(x: composable_drop::Cleanup<T>) {
    requires x != composable_drop::Cleanup<T>::Pending;
    requires forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
} by {
    let push = statement(1).call(0).entry;
    step_until(push);
    have before_move: forall (p: Box<T>) {
        x == composable_drop::Cleanup<T>::Value(p) implies
            Destruct::ready<T>(*p) and
            separate(memory((&a as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)]))
    } by {
        intro() {
            intro() {
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), composable_drop::Cleanup<T>(x));
                observe(composable_drop::Cleanup<T>(x));
                have contains(composable_drop::Cleanup<T>(x), Box<T>(p));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), Box<T>(p));
                observe(Box<T>(p));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have separate(statement(0).region(3).footprint, memory((p as (uint8*))[0..sizeof(T)]));
                have *p == old(*p);
                instantiate(forall (q: Box<T>) { x == composable_drop::Cleanup<T>::Value(q) implies Destruct::ready<T>(old(*q)) }, p);
                have Destruct::ready<T>(*p);
                close();
            }
        }
    }
    step_until(statement(2).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == x;
    have forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
        intro() {
            intro() {
                instantiate(before_move, p);
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have Destruct::ready<T>(at(push, *p));
                have *p == at(push, *p);
                close();
            }
        }
    }
    have forall (j: usize) { j < vec::len(a) implies Destruct::ready<composable_drop::Cleanup<T>>(vec::get(a, j)) } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(a, j) == x;
                rewrite(vec::get(a, j), x);
                close();
            }
        }
    }
    step_until(function.exit);
}

// Even Pending can be moved back out. The vector now owns no elements.
fn composable_drop::recover<T>(x: composable_drop::Cleanup<T>) -> Option<composable_drop::Cleanup<T>> {
    ensures result == Option<composable_drop::Cleanup<T>>::Some(x);
} by {
    step_until(statement(2).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == x;
    let pop = statement(2).call(0).entry;
    have 0u64 < vec::len(a);
    step();
    have vec::len(a) == vec::len(at(pop, a)) - 1;
    have vec::len(a) == 0u64;
    have statement(2).call(0).result == Option<composable_drop::Cleanup<T>>::Some(vec::get(at(pop, a), vec::len(a)));
    have statement(2).call(0).result == Option<composable_drop::Cleanup<T>>::Some(x);
    have forall (j: usize) { j < vec::len(a) implies Destruct::ready<composable_drop::Cleanup<T>>(vec::get(a, j)) } by {
        intro() {
            intro() {
                have 0u64 <= j;
                have vec::len(a) <= j;
                have not (j < vec::len(a));
                have false;
            }
        }
    }
    step_until(function.exit);
}

// Only the active payload of a live slot must be ready.
fn composable_drop::optional_batch<U>(a: Vec<Option<composable_drop::Cleanup<U>>>) {
    requires forall (j: usize) { j < vec::len(a) implies forall (z: Box<U>) {
        match vec::get(a, j) {
            Option::None => true,
            Option::Some(x) => (x != composable_drop::Cleanup<U>::Pending and
                (x == composable_drop::Cleanup<U>::Value(z) implies Destruct::ready<U>(*z))),
        }
    } };
} by {
    step_until(function.exit);
}

// Pair needs both cleanup proofs, at different type arguments.
fn composable_drop::parcels<U>(a: Vec<composable_drop::Parcel<U>>) {
    requires forall (j: usize) { j < vec::len(a) implies forall (z: Box<U>) { forall (w: Box<U>) {
        match vec::get(a, j) {
            composable_drop::Parcel::Item(x) => (x != composable_drop::Cleanup<U>::Pending and
                (x == composable_drop::Cleanup<U>::Value(z) implies Destruct::ready<U>(*z))),
            composable_drop::Parcel::Pair(first, second) => (
                (match first {
                    Option::None => true,
                    Option::Some(y) => (y != composable_drop::Cleanup<U>::Pending and
                        (y == composable_drop::Cleanup<U>::Value(w) implies Destruct::ready<U>(*w))),
                }) and (second != composable_drop::Cleanup<u32>::Pending)
            ),
            composable_drop::Parcel::Empty => true,
        }
    } } };
} by {
    step_until(function.exit);
}

// After pushing Some the guard must hold at the new index.
fn composable_drop::occupied<T>(x: composable_drop::Cleanup<T>) {
    requires x != composable_drop::Cleanup<T>::Pending;
    requires forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
} by {
    let push = statement(1).call(0).entry;
    step_until(push);
    have before_move: forall (p: Box<T>) {
        x == composable_drop::Cleanup<T>::Value(p) implies
            Destruct::ready<T>(*p) and
            separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<composable_drop::Cleanup<T>>>)]), memory((p as (uint8*))[0..sizeof(T)]))
    } by {
        intro() {
            intro() {
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<composable_drop::Cleanup<T>>>)]), composable_drop::Cleanup<T>(x));
                observe(composable_drop::Cleanup<T>(x));
                have contains(composable_drop::Cleanup<T>(x), Box<T>(p));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<composable_drop::Cleanup<T>>>)]), Box<T>(p));
                observe(Box<T>(p));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<composable_drop::Cleanup<T>>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have separate(statement(0).region(3).footprint, memory((p as (uint8*))[0..sizeof(T)]));
                have *p == old(*p);
                instantiate(forall (q: Box<T>) { x == composable_drop::Cleanup<T>::Value(q) implies Destruct::ready<T>(old(*q)) }, p);
                have Destruct::ready<T>(*p);
                close();
            }
        }
    }
    fold(Option<composable_drop::Cleanup<T>>(Option<composable_drop::Cleanup<T>>::Some(x)));
    step_until(statement(2).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == Option<composable_drop::Cleanup<T>>::Some(x);
    have forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
        intro() {
            intro() {
                instantiate(before_move, p);
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<composable_drop::Cleanup<T>>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have Destruct::ready<T>(at(push, *p));
                have *p == at(push, *p);
                close();
            }
        }
    }
    have forall (j: usize) { j < vec::len(a) implies forall (z: Box<T>) { match vec::get(a, j) {
        Option::None => true,
        Option::Some(y) => (y != composable_drop::Cleanup<T>::Pending and
            (y == composable_drop::Cleanup<T>::Value(z) implies Destruct::ready<T>(*z))),
    } } } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(a, j) == Option<composable_drop::Cleanup<T>>::Some(x);
                intro() {
                    instantiate(forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }, z);
                    rewrite(vec::get(a, j), Option<composable_drop::Cleanup<T>>::Some(x));
                    if x == composable_drop::Cleanup<T>::Value(z) {
                        have Destruct::ready<T>(*z);
                        close();
                    } else { close(); }
                }
            }
        }
    }
    step_until(function.exit);
}

// Pop the second slot, which may hold Pending. Only the first slot,
// known to be None, remains in the vector at scope exit.
fn composable_drop::recover_slot<T>(x: Option<composable_drop::Cleanup<T>>) -> Option<Option<composable_drop::Cleanup<T>>> {
    ensures result == Option<Option<composable_drop::Cleanup<T>>>::Some(x);
} by {
    step_until(statement(1).call(0).entry);
    fold(Option<composable_drop::Cleanup<T>>(Option<composable_drop::Cleanup<T>>::None));
    let one = statement(2).call(0).entry;
    step_until(one);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == Option<composable_drop::Cleanup<T>>::None;
    let pop = statement(3).call(0).entry;
    step_until(pop);
    have vec::len(a) == 2u64;
    have vec::get(a, 1u64) == x;
    instantiate(forall (k: usize) { k < vec::len(at(one, a)) implies vec::get(a, k) == vec::get(at(one, a), k) }, 0u64);
    have 0u64 < vec::len(at(one, a));
    have vec::get(a, 0u64) == vec::get(at(one, a), 0u64) by {
        apply(0u64 < vec::len(at(one, a)) implies vec::get(a, 0u64) == vec::get(at(one, a), 0u64));
    }
    have vec::get(a, 0u64) == Option<composable_drop::Cleanup<T>>::None;
    have 0u64 < vec::len(a);
    step();
    have vec::len(a) == vec::len(at(pop, a)) - 1;
    have vec::len(a) == 1u64;
    have statement(3).call(0).result == Option<Option<composable_drop::Cleanup<T>>>::Some(vec::get(at(pop, a), vec::len(a)));
    have statement(3).call(0).result == Option<Option<composable_drop::Cleanup<T>>>::Some(x);
    instantiate(forall (k: usize) { k < vec::len(a) implies vec::get(a, k) == vec::get(at(pop, a), k) }, 0u64);
    have 0u64 < vec::len(a);
    have vec::get(a, 0u64) == vec::get(at(pop, a), 0u64) by {
        apply(0u64 < vec::len(a) implies vec::get(a, 0u64) == vec::get(at(pop, a), 0u64));
    }
    have vec::get(a, 0u64) == Option<composable_drop::Cleanup<T>>::None;
    have forall (j: usize) { j < vec::len(a) implies forall (z: Box<T>) { match vec::get(a, j) {
        Option::None => true,
        Option::Some(y) => (y != composable_drop::Cleanup<T>::Pending and
            (y == composable_drop::Cleanup<T>::Value(z) implies Destruct::ready<T>(*z))),
    } } } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(a, j) == Option<composable_drop::Cleanup<T>>::None;
                intro() { close(); }
            }
        }
    }
    step_until(function.exit);
}

// Check each present row against its own length. The inner index is
// quantified outside the match, where a proposition is expected.
fn composable_drop::nested_batch<V>(a: Vec<Option<Vec<composable_drop::Cleanup<V>>>>) {
    requires forall (j: usize) { j < vec::len(a) implies forall (k: usize) { forall (z: Box<V>) {
        match vec::get(a, j) {
            Option::None => true,
            Option::Some(row) => (k < vec::len(row) implies
                vec::get(row, k) != composable_drop::Cleanup<V>::Pending and
                    (vec::get(row, k) == composable_drop::Cleanup<V>::Value(z) implies Destruct::ready<V>(*z))),
        }
    } } };
} by {
    step_until(function.exit);
}

// Scope exit also handles a vector of whole batches.
fn composable_drop::groups<V>(a: Vec<Vec<Option<Vec<composable_drop::Cleanup<V>>>>>) {
    requires Destruct::ready<Vec<Vec<Option<Vec<composable_drop::Cleanup<V>>>>>>(a);
} by {
    step_until(function.exit);
}

// Separate the payload from both local vector slots before the first
// push. The second slot is initialized while the box belongs to the row.
// Each move then preserves the readiness of that same payload.
fn composable_drop::packed_row<T>(x: composable_drop::Cleanup<T>) {
    requires x != composable_drop::Cleanup<T>::Pending;
    requires forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
} by {
    let push = statement(1).call(0).entry;
    step_until(push);
    have before_move: forall (p: Box<T>) {
        x == composable_drop::Cleanup<T>::Value(p) implies
            Destruct::ready<T>(*p) and
            separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)])) and
            separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), memory((p as (uint8*))[0..sizeof(T)]))
    } by {
        intro() {
            intro() {
                have separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), composable_drop::Cleanup<T>(x));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), composable_drop::Cleanup<T>(x));
                observe(composable_drop::Cleanup<T>(x));
                have contains(composable_drop::Cleanup<T>(x), Box<T>(p));
                have separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), Box<T>(p));
                have separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), Box<T>(p));
                observe(Box<T>(p));
                have separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)])) and
                    separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have separate(statement(0).region(3).footprint, memory((p as (uint8*))[0..sizeof(T)]));
                have *p == old(*p);
                instantiate(forall (q: Box<T>) { x == composable_drop::Cleanup<T>::Value(q) implies Destruct::ready<T>(old(*q)) }, p);
                have Destruct::ready<T>(*p);
                close();
            }
        }
    }
    let packed = statement(3).call(0).entry;
    step_until(packed);
    have vec::len(row) == 1u64;
    have vec::get(row, 0u64) == x;
    have forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
        intro() {
            intro() {
                instantiate(before_move, p);
                have separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)])) and
                    separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                have Destruct::ready<T>(at(push, *p));
                have separate(statement(2).region(3).footprint, memory((p as (uint8*))[0..sizeof(T)]));
                have *p == at(statement(2).call(0).exit, *p);
                have *p == at(statement(2).call(0).entry, *p);
                have *p == at(push, *p);
                close();
            }
        }
    }
    fold(Option<Vec<composable_drop::Cleanup<T>>>(Option<Vec<composable_drop::Cleanup<T>>>::Some(row)));
    step_until(statement(4).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == Option<Vec<composable_drop::Cleanup<T>>>::Some(at(packed, row));
    have forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
        intro() {
            intro() {
                instantiate(before_move, p);
                have separate(memory((&row as (uint8*))[0..sizeof(Vec<composable_drop::Cleanup<T>>)]), memory((p as (uint8*))[0..sizeof(T)])) and
                    separate(memory((&a as (uint8*))[0..sizeof(Vec<Option<Vec<composable_drop::Cleanup<T>>>>)]), memory((p as (uint8*))[0..sizeof(T)]));
                instantiate(forall (q: Box<T>) { x == composable_drop::Cleanup<T>::Value(q) implies Destruct::ready<T>(at(packed, *q)) }, p);
                have Destruct::ready<T>(at(packed, *p));
                have *p == at(packed, *p);
                close();
            }
        }
    }
    have forall (j: usize) { j < vec::len(a) implies forall (k: usize) {
        forall (z: Box<T>) { match vec::get(a, j) {
            Option::None => true,
            Option::Some(r) => (k < vec::len(r) implies vec::get(r, k) != composable_drop::Cleanup<T>::Pending and
                (vec::get(r, k) == composable_drop::Cleanup<T>::Value(z) implies Destruct::ready<T>(*z))),
        }
    } } } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(a, j) == Option<Vec<composable_drop::Cleanup<T>>>::Some(at(packed, row));
                intro() {
                    have vec::len(at(packed, row)) == 1u64;
                    intro() {
                        instantiate(forall (p: Box<T>) { x == composable_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }, z);
                        rewrite(vec::get(a, j), Option<Vec<composable_drop::Cleanup<T>>>::Some(at(packed, row)));
                        if k < vec::len(at(packed, row)) {
                            apply(singleton_index(k));
                            have vec::get(at(packed, row), k) == x;
                            rewrite(vec::get(at(packed, row), k), x);
                            if x == composable_drop::Cleanup<T>::Value(z) {
                                have Destruct::ready<T>(*z);
                                close();
                            } else { close(); }
                        } else { close(); }
                    }
                }
            }
        }
    }
    step_until(function.exit);
}

// The removed row may contain Pending. The remaining None owns no row.
fn composable_drop::recover_row<T>(x: Option<Vec<composable_drop::Cleanup<T>>>) -> Option<Vec<composable_drop::Cleanup<T>>> {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    fold(Option<Vec<composable_drop::Cleanup<T>>>(Option<Vec<composable_drop::Cleanup<T>>>::None));
    let one = statement(2).call(0).entry;
    step_until(one);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == x;
    let removal = statement(3).call(0).entry;
    step_until(removal);
    have vec::len(a) == 2u64;
    have vec::get(a, 1u64) == Option<Vec<composable_drop::Cleanup<T>>>::None;
    instantiate(forall (k: usize) { k < vec::len(at(one, a)) implies vec::get(a, k) == vec::get(at(one, a), k) }, 0u64);
    have 0u64 < vec::len(at(one, a));
    have vec::get(a, 0u64) == vec::get(at(one, a), 0u64) by {
        apply(0u64 < vec::len(at(one, a)) implies vec::get(a, 0u64) == vec::get(at(one, a), 0u64));
    }
    have vec::get(a, 0u64) == x;
    have 0u64 < vec::len(a);
    step();
    have vec::len(a) == vec::len(at(removal, a)) - 1;
    have vec::len(a) == 1u64;
    have statement(3).call(0).result == vec::get(at(removal, a), 0u64);
    have statement(3).call(0).result == x;
    instantiate(forall (k: usize) { 0u64 <= k and k < vec::len(a) implies vec::get(a, k) == vec::get(at(removal, a), k + 1) }, 0u64);
    have 0u64 <= 0u64 and 0u64 < vec::len(a);
    have vec::get(a, 0u64) == vec::get(at(removal, a), 0u64 + 1) by {
        apply(0u64 <= 0u64 and 0u64 < vec::len(a) implies vec::get(a, 0u64) == vec::get(at(removal, a), 0u64 + 1));
    }
    have vec::get(a, 0u64) == vec::get(at(removal, a), 1u64);
    have vec::get(a, 0u64) == Option<Vec<composable_drop::Cleanup<T>>>::None;
    have forall (j: usize) { j < vec::len(a) implies forall (k: usize) { forall (z: Box<T>) { match vec::get(a, j) {
        Option::None => true,
        Option::Some(y) => (k < vec::len(y) implies vec::get(y, k) != composable_drop::Cleanup<T>::Pending and
            (vec::get(y, k) == composable_drop::Cleanup<T>::Value(z) implies Destruct::ready<T>(*z))),
    } } } } by {
        intro() {
            intro() {
                apply(singleton_index(j));
                have vec::get(a, j) == Option<Vec<composable_drop::Cleanup<T>>>::None;
                intro() { intro() { close(); } }
            }
        }
    }
    step_until(function.exit);
}
