verifying "slot.rs";

fn owned_options::full<T>(x: T) -> Option<Box<T>> {
    produces Option<Box<T>>(result);
    ensures exists (p: Box<T>) { result == Option<Box<T>>::Some(p) and *p == x };
} by {
    step_until(function.exit);
    have exists (p: Box<T>) { result == Option<Box<T>>::Some(p) and *p == x } by {
        witness(statement(0).call(0).result);
    }
}

// The result and parameter below transfer their type resources implicitly.
fn owned_options::empty<T>() -> Option<Box<T>> {
    ensures result == Option<Box<T>>::None;
}

fn owned_options::discard<T>(slot: Option<Box<T>>) {
    requires Destruct::ready<Option<Box<T>>>(slot);
} by {
    match slot {
        Option::Some(b) => {
            unfold(Option<Box<T>>(slot));
            unfold(Box<T>(b));
            step_until(function.exit);
        },
        Option::None => {
            unfold(Option<Box<T>>(slot));
            step_until(function.exit);
        },
    }
}

// The implicit proof names the payload of the compiler's temporary.
fn owned_options::dispose<T>(slot: Option<Box<T>>) {
    requires Destruct::ready<Option<Box<T>>>(slot);
}

fn owned_options::take<T>(slot: &mut Option<Box<T>>) -> Option<Box<T>> {
    owns *slot;
    consumes Option<Box<T>>(*slot);
    produces Option<Box<T>>(result);
    ensures result == old(*slot);
    ensures *slot == Option<Box<T>>::None;
    ensures match result { Option::None => true, Option::Some(p) => (*p == old(*p)) };
} by {
    match *slot {
        Option::None => {
            step_until(function.exit);
            have result == Option<Box<T>>::None;
        },
        Option::Some(ptr) => {
            unfold(Option<Box<T>>(*slot));
            unfold(Box<T>(ptr));
            have separate(memory((ptr as (uint8*))[0..sizeof(T)]), memory(*slot));
            step_until(function.exit);
            have result == Option<Box<T>>::Some(ptr);
            have separate(statement(0).call(0).footprint, memory((ptr as (uint8*))[0..sizeof(T)]));
            have *ptr == old(*ptr);
            fold(Box<T>(ptr));
            fold(Option<Box<T>>(result));
        },
    }
}

fn owned_options::round_trip<T>(x: T) -> T {
    ensures result == x;
} by {
    step_until(statement(0).call(0).entry);
    step();
    let ptr = obtain(exists (p: Box<T>) { statement(0).call(0).result == Option<Box<T>>::Some(p) and *p == x });
    have *ptr == x;
    unfold(Option<Box<T>>(statement(0).call(0).result));
    unfold(Box<T>(ptr));
    have separate(memory((ptr as (uint8*))[0..sizeof(T)]), memory(slot));
    fold(Box<T>(ptr));
    fold(Option<Box<T>>(statement(0).call(0).result));
    step_until(statement(1).call(0).entry);
    have slot == Option<Box<T>>::Some(ptr);
    have separate(statement(0).region(5).footprint, memory((ptr as (uint8*))[0..sizeof(T)]));
    have *ptr == at(statement(0).call(0).exit, *ptr);
    have *ptr == x;
    step_until(statement(2).call(0).entry);
    have first == Option<Box<T>>::Some(ptr);
    have forall (o: Option<Box<T>>) { first == o implies match o { Option::None => true, Option::Some(p) => (*p == at(statement(1).call(0).entry, *p)) } } by { intro() { intro() { rewrite(o, first); close(); } } }
    instantiate(forall (o: Option<Box<T>>) { first == o implies match o { Option::None => true, Option::Some(p) => (*p == at(statement(1).call(0).entry, *p)) } }, Option<Box<T>>::Some(ptr));
    have *ptr == at(statement(1).call(0).entry, *ptr) by {
        if *ptr == at(statement(1).call(0).entry, *ptr) { close(); } else { close(); }
    }
    have slot == Option<Box<T>>::None;
    unfold(Option<Box<T>>(first));
    unfold(Box<T>(ptr));
    have *ptr == x;
    step();
    have statement(2).call(0).result == Option<Box<T>>::None;
    unfold(Option<Box<T>>(statement(2).call(0).result));
    have separate(statement(2).call(0).footprint, memory((ptr as (uint8*))[0..sizeof(T)]));
    have *ptr == at(statement(2).call(0).entry, *ptr);
    have *ptr == x;
    step_until(function.exit);
}

fn owned_options::nested(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(0).call(1).entry);
    fold(Box<u32>(statement(0).call(0).result));
    step_until(call(Box::drop<u32>, 0).entry);
    unfold(Box<u32>(statement(0).call(1).result));
    step_until(function.exit);
}

// The same contract moves the resource of an abstract U, a box, or a scalar.
fn owned_options::forward<U>(slot: Option<U>) -> Option<U> {
    ensures result == slot;
}

fn owned_options::pass<T>(slot: Option<Box<T>>) -> Option<Box<T>> {
    ensures result == slot;
}

fn owned_options::scalar(slot: Option<u32>) -> Option<u32> {
    ensures result == slot;
}

// The library moves ownership out of the selected variant.
fn owned_options::extract<T>(slot: Option<Box<T>>) -> Box<T> {
    produces Box<T>(result);
    requires slot != Option<Box<T>>::None;
    ensures slot == Option<Box<T>>::Some(result);
}

// Retain the payload's entry value as well as the address of its box.
fn owned_options::direct<T>(value: T) -> T {
    ensures result == value;
} by {
    step_until(statement(0).call(0).entry);
    let { result: ptr } = step();
    have *ptr == value;
    fold(Box<T>(ptr));
    step_until(statement(0).call(1).entry);
    fold(Option<Box<T>>(Option<Box<T>>::Some(ptr)));
    let { result: out } = step();
    have out == ptr;
    instantiate(forall (v: Box<T>) {
        Option<Box<T>>::Some(ptr) == Option<Box<T>>::Some(v) implies
            out == v and *out == at(statement(0).call(1).entry, *v)
    }, ptr);
    unfold(Box<T>(out));
    have *out == at(statement(0).call(1).entry, *ptr);
    have *out == value;
    step_until(function.exit);
}

// Rust drops the fallback when the slot is full.
fn owned_options::or_default<T>(slot: Option<Box<T>>, fallback: Box<T>) -> Box<T> {
    requires slot != Option<Box<T>>::None implies Destruct::ready<Box<T>>(fallback);
    consumes Box<T>(fallback);
    produces Box<T>(result);
    ensures slot == Option<Box<T>>::None implies result == fallback;
    ensures slot != Option<Box<T>>::None implies slot == Option<Box<T>>::Some(result);
} by {
    match slot {
        Option::None => {
            step_until(function.exit);
            have result == fallback;
        },
        Option::Some(b) => {
            step_until(function.exit);
            have result == click::rust::option::unwrap_or(slot, fallback);
            have slot == Option<Box<T>>::Some(b);
            have click::rust::option::unwrap_or(slot, fallback) == click::rust::option::unwrap_or(Option<Box<T>>::Some(b), fallback);
            have click::rust::option::unwrap_or(Option<Box<T>>::Some(b), fallback) == b by {
                reveal(click::rust::option::unwrap_or(Option<Box<T>>::Some(b), fallback));
                close();
            }
            have result == b;
        },
    }
}

// Instantiate the implicit transfers at a scalar and exercise both variants.
fn owned_options::clear(x: u32) -> Option<Box<u32>> {
    ensures result == Option<Box<u32>>::None;
}

// The generic proof also applies when the payload occupies no bytes.
fn owned_options::marker_trip() {
    ensures true;
}

// A different enum and a nonempty error variant exercise the same rule.
// The witness is a value of the rigid type, with no assumed layout.
fn owned_options::extract_ok<T>(input: Result<T, u32>) -> T {
    requires exists (v: T) { input == Result<T, u32>::Ok(v) };
    ensures input == Result<T, u32>::Ok(result);
}

fn owned_options::drop_result<T>(input: Result<Box<T>, u32>) {
    requires Destruct::ready<Result<Box<T>, u32>>(input);
} by {
    match input {
        Result::Ok(b) => {
            unfold(Result<Box<T>, u32>(input));
            unfold(Box<T>(b));
            step_until(function.exit);
        },
        Result::Err(code) => {
            unfold(Result<Box<T>, u32>(input));
            step_until(function.exit);
        },
    }
}

// The instantiated record owns a box through its field. Read the value
// and return the box to the record before the implicit drop.
fn owned_options::owner_trip(x: u32) -> u32 {
    ensures result == x;
} by {
    step_until(statement(1).call(0).entry);
    fold(Box<u32>(statement(0).call(0).result));
    step_until(statement(2).entry);
    unfold(Box<u32>(out.value));
    step_until(call(mem::drop<owned_options::Wrap<Box<u32>>>, 0).entry);
    fold(Box<u32>(out.value));
    step_until(function.exit);
}

// Move T across the allocation boundary, preserving its value and ownership.
fn owned_options::unbox_some<T>(slot: Option<Box<T>>) -> Option<T> {
    ensures slot == Option<Box<T>>::None implies result == Option<T>::None;
    ensures forall (p: Box<T>) {
        slot == Option<Box<T>>::Some(p) implies result == Option<T>::Some(old(*p))
    };
}

fn owned_options::box_some<T>(slot: Option<T>) -> Option<Box<T>> {
    ensures slot == Option<T>::None implies result == Option<Box<T>>::None;
    ensures forall (x: T) {
        slot == Option<T>::Some(x) implies exists (p: Box<T>) {
            result == Option<Box<T>>::Some(p) and *p == x
        }
    };
} by {
    match slot {
        Option::Some(v) => {
            step_until(function.exit);
            have forall (x: T) {
                slot == Option<T>::Some(x) implies exists (p: Box<T>) {
                    result == Option<Box<T>>::Some(p) and *p == x
                }
            } by {
                intro(y) {
                    intro() { witness(call(Box::new<T>, 0).result); }
                }
            }
        },
        Option::None => { step_until(function.exit); },
    }
}
