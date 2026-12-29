import click::rust::vec;

verifying "slot.rs";

impl<T> Drop for composable_drop::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != composable_drop::Cleanup<T>::Pending;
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
    } by {
        step_until(call(composable_drop::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            composable_drop::Cleanup::Value(b) => {
                unfold(composable_drop::Cleanup<T>(self));
                unfold(Box<T>(b));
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
    requires x != composable_drop::Cleanup<U>::Pending;
} by {
    step_until(function.exit);
}

fn composable_drop::batch<U>(a: Vec<composable_drop::Cleanup<U>>) {
    requires forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<U>::Pending };
} by {
    step_until(function.exit);
}

fn composable_drop::wrapped(a: Vec<composable_drop::Cleanup<u32>>) {
    requires forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<u32>::Pending };
} by {
    step_until(function.exit);
}

fn composable_drop::singleton<T>(x: composable_drop::Cleanup<T>) {
    requires x != composable_drop::Cleanup<T>::Pending;
} by {
    step_until(statement(2).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == x;
    have forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<T>::Pending } by {
        intro() {
            intro() {
                have j < 1u64;
                have j == 0u64;
                have vec::get(a, j) == x;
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
    have forall (j: usize) { j < vec::len(a) implies vec::get(a, j) != composable_drop::Cleanup<T>::Pending } by {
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
    requires forall (j: usize) { j < vec::len(a) implies match vec::get(a, j) {
        Option::None => true,
        Option::Some(x) => (x != composable_drop::Cleanup<U>::Pending),
    } };
} by {
    step_until(function.exit);
}

// Pair needs both cleanup proofs, at different type arguments.
fn composable_drop::parcels<U>(a: Vec<composable_drop::Parcel<U>>) {
    requires forall (j: usize) { j < vec::len(a) implies match vec::get(a, j) {
        composable_drop::Parcel::Item(x) => (x != composable_drop::Cleanup<U>::Pending),
        composable_drop::Parcel::Pair(first, second) => (
            (match first {
                Option::None => true,
                Option::Some(y) => (y != composable_drop::Cleanup<U>::Pending),
            }) and (second != composable_drop::Cleanup<u32>::Pending)
        ),
        composable_drop::Parcel::Empty => true,
    } };
} by {
    step_until(function.exit);
}

// After pushing Some the guard must hold at the new index.
fn composable_drop::occupied<T>(x: composable_drop::Cleanup<T>) {
    requires x != composable_drop::Cleanup<T>::Pending;
} by {
    step_until(statement(1).call(0).entry);
    fold(Option<composable_drop::Cleanup<T>>(Option<composable_drop::Cleanup<T>>::Some(x)));
    step_until(statement(2).call(0).entry);
    have vec::len(a) == 1u64;
    have vec::get(a, 0u64) == Option<composable_drop::Cleanup<T>>::Some(x);
    have forall (j: usize) { j < vec::len(a) implies match vec::get(a, j) {
        Option::None => true,
        Option::Some(y) => (y != composable_drop::Cleanup<T>::Pending),
    } } by {
        intro() {
            intro() {
                have j < 1u64;
                have j == 0u64;
                have vec::get(a, j) == Option<composable_drop::Cleanup<T>>::Some(x);
                rewrite(vec::get(a, j), Option<composable_drop::Cleanup<T>>::Some(x));
                match x {
                    composable_drop::Cleanup::Value(b) => {
                        rewrite(x, composable_drop::Cleanup<T>::Value(b));
                        close();
                    },
                    composable_drop::Cleanup::Counter(n) => {
                        rewrite(x, composable_drop::Cleanup<T>::Counter(n));
                        close();
                    },
                    composable_drop::Cleanup::Pending => { have false; },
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
    have forall (j: usize) { j < vec::len(a) implies match vec::get(a, j) {
        Option::None => true,
        Option::Some(y) => (y != composable_drop::Cleanup<T>::Pending),
    } } by {
        intro() {
            intro() {
                have j < 1u64;
                have j == 0u64;
                have vec::get(a, j) == Option<composable_drop::Cleanup<T>>::None;
                close();
            }
        }
    }
    step_until(function.exit);
}
