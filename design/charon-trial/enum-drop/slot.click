verifying "slot.rs";

impl<T> Drop for enum_drop::Cleanup<T> {
    fn drop(&mut self) {
        requires *self != enum_drop::Cleanup<T>::Pending;
        requires forall (p: Box<T>) { *self == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
        ensures forall (p: Box<T>) { *self == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
        ensures *self == old(*self);
    } by {
        match *self {
            enum_drop::Cleanup::Value(b) => { step_until(function.exit); },
            enum_drop::Cleanup::Counter(n) => {
                unfold(enum_drop::Cleanup<T>(*self));
                unfold(Box<u32>(n));
                have separate(memory(*self), memory(*n));
                step_until(function.exit);
                have *n == 0u32;
                have separate(statement(0).statement(1).footprint, memory(*self));
                have *self == old(*self);
                have *self == enum_drop::Cleanup<T>::Counter(n);
            },
            enum_drop::Cleanup::Pending => { have false; step_until(function.exit); },
        }
    }
}

fn enum_drop::dispose<T>(a: enum_drop::Cleanup<T>) {
    requires forall (p: Box<T>) { a == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) };
    requires a != enum_drop::Cleanup<T>::Pending;
} by {
    step_until(call(enum_drop::Cleanup<T>::drop, 0).entry);
    step();
    match a {
        enum_drop::Cleanup::Value(b) => {
            unfold(enum_drop::Cleanup<T>(a));
            unfold(Box<T>(b));
            instantiate(forall (p: Box<T>) { a == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }, b);
            step_until(function.exit);
        },
        enum_drop::Cleanup::Counter(n) => {
            unfold(enum_drop::Cleanup<T>(a));
            unfold(Box<u32>(n));
            step_until(function.exit);
        },
        enum_drop::Cleanup::Pending => { have false; step_until(function.exit); },
    }
}

fn enum_drop::explicit(a: enum_drop::Cleanup<u32>) {
    requires a != enum_drop::Cleanup<u32>::Pending;
} by {
    step_until(call(enum_drop::Cleanup<u32>::drop, 0).entry);
    step();
    match a {
        enum_drop::Cleanup::Value(b) => {
            unfold(enum_drop::Cleanup<u32>(a));
            unfold(Box<u32>(b));
            step_until(function.exit);
        },
        enum_drop::Cleanup::Counter(n) => {
            unfold(enum_drop::Cleanup<u32>(a));
            unfold(Box<u32>(n));
            step_until(function.exit);
        },
        enum_drop::Cleanup::Pending => { have false; step_until(function.exit); },
    }
}

fn enum_drop::constructed<T>(x: Box<T>) {
    requires Destruct::ready<T>(*x);
    consumes Box<T>(x);
} by {
    step_until(call(enum_drop::Cleanup<T>::drop, 0).entry);
    have enum_drop::constructed.compound_literal(0) == enum_drop::Cleanup<T>::Value(x);
    have forall (p: Box<T>) { enum_drop::constructed.compound_literal(0) == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) } by {
        intro() {
            intro() {
                have p == x;
                have *p == *x;
                close();
            }
        }
    }
    fold(enum_drop::Cleanup<T>(enum_drop::Cleanup<T>::Value(x)));
    step();
    unfold(enum_drop::Cleanup<T>(enum_drop::Cleanup<T>::Value(x)));
    unfold(Box<T>(x));
    have enum_drop::constructed.compound_literal(0) == enum_drop::Cleanup<T>::Value(x);
    instantiate(forall (p: Box<T>) { enum_drop::constructed.compound_literal(0) == enum_drop::Cleanup<T>::Value(p) implies Destruct::ready<T>(*p) }, x);
    step_until(function.exit);
}
