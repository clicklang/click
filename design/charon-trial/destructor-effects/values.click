import click::rust::vec;
verifying "values.rs";

impl<T> Drop for destructor_effects::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != destructor_effects::Cleanup<T>::Pending;
        ensures *self == old(*self);
    } by {
        match *self {
            destructor_effects::Cleanup::Ready(b) => { step_until(function.exit); },
            destructor_effects::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

impl<T> Destruct for destructor_effects::Cleanup<T> {
    fn drop_glue(self) {
        requires self != destructor_effects::Cleanup<T>::Pending;
    } by {
        step_until(call(destructor_effects::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            destructor_effects::Cleanup::Ready(b) => {
                unfold(destructor_effects::Cleanup<T>(self));
                unfold(Box<T>(b));
                step_until(function.exit);
            },
            destructor_effects::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

fn destructor_effects::pass<T>(x: T) -> T {
    ensures result == x;
}

fn destructor_effects::swap<T>(left: &mut T, right: &mut T) {
    owns *left;
    owns *right;
    ensures *left == old(*right);
    ensures *right == old(*left);
}

fn destructor_effects::discard<T>(x: T) {
}

fn destructor_effects::keep_first<U>(first: U, second: U) -> U {
    ensures result == first;
}

fn destructor_effects::expire<A, B>(x: A, y: B) {
}

fn destructor_effects::choose<A>(x: A, y: A, keep_second: bool) -> A {
    ensures keep_second == true implies result == y;
    ensures keep_second == false implies result == x;
}

// Even a pending entry can be moved and exchanged.
fn destructor_effects::relay<T>(v: Vec<Option<destructor_effects::Cleanup<T>>>) -> Vec<Option<destructor_effects::Cleanup<T>>> {
    ensures result == v;
}

fn destructor_effects::exchange<T>(a: &mut Vec<Option<destructor_effects::Cleanup<T>>>, b: &mut Vec<Option<destructor_effects::Cleanup<T>>>) {
    ensures *a == old(*b);
    ensures *b == old(*a);
}

fn destructor_effects::clear<T>(v: Vec<Option<destructor_effects::Cleanup<T>>>) {
    requires forall (j: usize) { j < vec::len(v) implies match vec::get(v, j) {
        Option::None => true,
        Option::Some(x) => (x != destructor_effects::Cleanup<T>::Pending),
    } };
} by {
    step_until(function.exit);
}

// The arguments have identical types. Only a reaches the destructor.
fn destructor_effects::select<T>(a: Vec<Option<destructor_effects::Cleanup<T>>>, b: Vec<Option<destructor_effects::Cleanup<T>>>) -> Vec<Option<destructor_effects::Cleanup<T>>> {
    requires forall (j: usize) { j < vec::len(a) implies match vec::get(a, j) {
        Option::None => true,
        Option::Some(x) => (x != destructor_effects::Cleanup<T>::Pending),
    } };
    ensures result == b;
} by {
    step_until(function.exit);
}

// Each value dropped at scope exit has its own requirement.
fn destructor_effects::finish<U>(x: destructor_effects::Cleanup<U>, y: Option<destructor_effects::Cleanup<U>>) {
    requires x != destructor_effects::Cleanup<U>::Pending;
    requires match y {
        Option::None => true,
        Option::Some(v) => (v != destructor_effects::Cleanup<U>::Pending),
    };
} by {
    step_until(function.exit);
}

// Either branch may run, so both potential drops need their guards.
fn destructor_effects::choose_ready<A>(a: destructor_effects::Cleanup<A>, b: destructor_effects::Cleanup<A>, keep_b: bool) -> destructor_effects::Cleanup<A> {
    requires a != destructor_effects::Cleanup<A>::Pending;
    requires b != destructor_effects::Cleanup<A>::Pending;
    ensures keep_b == true implies result == b;
    ensures keep_b == false implies result == a;
}
