import click::rust::vec;
verifying "values.rs";

impl<T> Drop for destructor_effects::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != destructor_effects::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { *self == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
        ensures forall (p: Box<T>) { *self == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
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
        requires forall (p: Box<T>) { self == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) };
    } by {
        step_until(call(destructor_effects::Cleanup<T>::drop, 0).entry);
        step();
        match self {
            destructor_effects::Cleanup::Ready(b) => {
                unfold(destructor_effects::Cleanup<T>(self));
                unfold(Box<T>(b));
                have self == destructor_effects::Cleanup<T>::Ready(b);
                instantiate(forall (p: Box<T>) { self == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p) }, b);
                have Destruct::ready<T>(*b);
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
    consumes T(x);
    requires Destruct::ready<T>(x);
}

fn destructor_effects::keep_first<U>(first: U, second: U) -> U {
    requires Destruct::ready<U>(second);
    ensures result == first;
}

fn destructor_effects::expire<A, B>(x: A, y: B) {
    requires Destruct::ready<A>(x);
    requires Destruct::ready<B>(y);
}

fn destructor_effects::choose<A>(x: A, y: A, keep_second: bool) -> A {
    requires keep_second == true implies Destruct::ready<A>(x);
    requires keep_second == false implies Destruct::ready<A>(y);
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
    // Spell out the consuming contract here. select uses the operation.
    requires forall (j: usize) { j < vec::len(v) implies forall (p: Box<T>) {
        match vec::get(v, j) {
            Option::None => true,
            Option::Some(x) => (
                x != destructor_effects::Cleanup<T>::Pending and
                (x == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(*p))
            ),
        }
    } };
} by {
    step_until(function.exit);
}

// The arguments have identical types. Only a reaches the destructor.
fn destructor_effects::select<T>(a: Vec<Option<destructor_effects::Cleanup<T>>>, b: Vec<Option<destructor_effects::Cleanup<T>>>) -> Vec<Option<destructor_effects::Cleanup<T>>> {
    requires Destruct::ready<Vec<Option<destructor_effects::Cleanup<T>>>>(a);
    ensures result == b;
} by {
    step_until(function.exit);
}

// Each value dropped at scope exit has its own requirement.
fn destructor_effects::finish<U>(x: destructor_effects::Cleanup<U>, y: Option<destructor_effects::Cleanup<U>>) {
    requires Destruct::ready<destructor_effects::Cleanup<U>>(x);
    requires Destruct::ready<Option<destructor_effects::Cleanup<U>>>(y);
} by {
    step_until(function.exit);
}

// Only the unreturned input must be ready on the selected branch.
fn destructor_effects::choose_ready<A>(a: destructor_effects::Cleanup<A>, b: destructor_effects::Cleanup<A>, keep_b: bool) -> destructor_effects::Cleanup<A> {
    requires keep_b == true implies Destruct::ready<destructor_effects::Cleanup<A>>(a);
    requires keep_b == false implies Destruct::ready<destructor_effects::Cleanup<A>>(b);
    ensures keep_b == true implies result == b;
    ensures keep_b == false implies result == a;
}

// A record combines the requirements of its fields. The move into the
// argument slot copies the record while leaving the pointee unchanged.
fn destructor_effects::clear_wrapper<T>(v: destructor_effects::Wrapper<destructor_effects::Cleanup<T>>) {
    requires Destruct::ready<destructor_effects::Wrapper<destructor_effects::Cleanup<T>>>(v);
} by {
    step();
    match v.field {
        destructor_effects::Cleanup::Ready(b) => {
            unfold(destructor_effects::Cleanup<T>(v.field));
            unfold(Box<T>(b));
            instantiate(forall (p: Box<T>) {
                old(v.field) == destructor_effects::Cleanup<T>::Ready(p) implies Destruct::ready<T>(old(*p))
            }, b);
            step_until(call(0).entry);
            have separate(
                memory((statement(0).region(3).result as (uint8*))[0..sizeof(destructor_effects::Wrapper<destructor_effects::Cleanup<T>>)]),
                memory((b as (uint8*))[0..sizeof(T)])
            );
            have separate(statement(0).region(4).footprint, memory((b as (uint8*))[0..sizeof(T)]));
            have *b == old(*b);
            have v.field == destructor_effects::Cleanup<T>::Ready(b);
            fold(Box<T>(b));
            fold(destructor_effects::Cleanup<T>(v.field));
            step_until(function.exit);
        },
        destructor_effects::Cleanup::Pending => { have false; step_until(function.exit); },
    }
}
