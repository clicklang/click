import click::rust::vec;

verifying "slot.rs";

fn owned_variants::drop_result<T, E>(input: Result<Box<T>, Box<E>>) {
    requires Destruct::ready<Result<Box<T>, Box<E>>>(input);
} by {
    match input {
        Result::Ok(b) => {
            unfold(Result<Box<T>, Box<E>>(input));
            unfold(Box<T>(b));
            step_until(function.exit);
        },
        Result::Err(e) => {
            unfold(Result<Box<T>, Box<E>>(input));
            unfold(Box<E>(e));
            step_until(function.exit);
        },
    }
}

// A move of the whole value needs no case split.
fn owned_variants::forward<T, E>(input: Result<T, E>) -> Result<T, E> {
    ensures result == input;
}

// Move the selected resource into the opposite variant of a different instance.
fn owned_variants::flip<T, E>(input: Result<T, E>) -> Result<E, T> {
    ensures forall (v: T) { input == Result<T, E>::Ok(v) implies result == Result<E, T>::Err(v) };
    ensures forall (e: E) { input == Result<T, E>::Err(e) implies result == Result<E, T>::Ok(e) };
} by {
    match input {
        Result::Ok(v) => {
            unfold(Result<T, E>(input));
            step_until(function.exit);
            have result == Result<E, T>::Err(v);
            fold(Result<E, T>(result));
        },
        Result::Err(e) => {
            unfold(Result<T, E>(input));
            step_until(function.exit);
            have result == Result<E, T>::Ok(e);
            fold(Result<E, T>(result));
        },
    }
}

// The same field type in both variants still gives exactly one box.
fn owned_variants::into_inner<T>(input: Result<Box<T>, Box<T>>) -> Box<T> {
    produces Box<T>(result);
    ensures input == Result<Box<T>, Box<T>>::Ok(result) or input == Result<Box<T>, Box<T>>::Err(result);
} by {
    match input {
        Result::Ok(v) => {
            unfold(Result<Box<T>, Box<T>>(input));
            step_until(function.exit);
            have result == v;
        },
        Result::Err(e) => {
            unfold(Result<Box<T>, Box<T>>(input));
            step_until(function.exit);
            have result == e;
        },
    }
}

fn owned_variants::nested<T, E>(input: Result<Option<Box<T>>, Box<E>>) -> Result<Option<Box<T>>, Box<E>> {
    ensures result == input;
}

// The same rule applies to the crate's own enum.
fn owned_variants::reverse<A, B>(input: owned_variants::Either<A, B>) -> owned_variants::Either<B, A> {
    ensures forall (v: A) { input == owned_variants::Either<A, B>::Left(v) implies result == owned_variants::Either<B, A>::Right(v) };
    ensures forall (e: B) { input == owned_variants::Either<A, B>::Right(e) implies result == owned_variants::Either<B, A>::Left(e) };
} by {
    match input {
        owned_variants::Either::Left(v) => {
            unfold(owned_variants::Either<A, B>(input));
            step_until(function.exit);
            have result == owned_variants::Either<B, A>::Right(v);
            fold(owned_variants::Either<B, A>(result));
        },
        owned_variants::Either::Right(e) => {
            unfold(owned_variants::Either<A, B>(input));
            step_until(function.exit);
            have result == owned_variants::Either<B, A>::Left(e);
            fold(owned_variants::Either<B, A>(result));
        },
    }
}

// The two payloads have different drop protocols.
fn owned_variants::drop_either<T, E>(input: owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>) {
    requires forall (v: Vec<Option<Box<T>>>) { input == owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>::Left(v) implies Destruct::ready<Vec<Option<Box<T>>>>(v) };
    requires match input {
        owned_variants::Either::Left(v) => true,
        owned_variants::Either::Right(e) => Destruct::ready<E>(*e),
    };
} by {
    match input {
        owned_variants::Either::Left(v) => {
            unfold(owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>(input));
            instantiate(forall (a: Vec<Option<Box<T>>>) { input == owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>::Left(a) implies Destruct::ready<Vec<Option<Box<T>>>>(a) }, v);
            have Destruct::ready<Vec<Option<Box<T>>>>(v) by {
                apply(input == owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>::Left(v) implies Destruct::ready<Vec<Option<Box<T>>>>(v));
            }
            step_until(function.exit);
        },
        owned_variants::Either::Right(e) => {
            unfold(owned_variants::Either<Vec<Option<Box<T>>>, Box<E>>(input));
            unfold(Box<E>(e));
            step_until(function.exit);
        },
    }
}

// The scalar tag is field zero. Only Pair drops two allocations.
fn owned_variants::drop_packet<T, E>(input: owned_variants::Packet<T, E>) {
    requires match input {
        owned_variants::Packet::Empty => true,
        owned_variants::Packet::One(a) => Destruct::ready<T>(*a),
        owned_variants::Packet::Pair(tag, a, b) => Destruct::ready<T>(*a),
    };
    requires match input {
        owned_variants::Packet::Empty => true,
        owned_variants::Packet::One(a) => true,
        owned_variants::Packet::Pair(tag, a, b) => Destruct::ready<E>(*b),
    };
} by {
    match input {
        owned_variants::Packet::Empty => {
            unfold(owned_variants::Packet<T, E>(input));
            step_until(function.exit);
        },
        owned_variants::Packet::One(a) => {
            unfold(owned_variants::Packet<T, E>(input));
            unfold(Box<T>(a));
            step_until(function.exit);
        },
        owned_variants::Packet::Pair(tag, a, b) => {
            unfold(owned_variants::Packet<T, E>(input));
            unfold(Box<T>(a));
            unfold(Box<E>(b));
            have separate(memory((a as (uint8*))[0..sizeof(T)]), memory((b as (uint8*))[0..sizeof(E)]));
            have Destruct::ready<E>(*b);
            step_until(call(mem::drop<E>, 0).entry);
            have *b == old(*b);
            step_until(function.exit);
        },
    }
}

// Push and pop the folded owner without inspecting the payload.
fn owned_variants::round_trip<T, E>(input: Result<Box<T>, Box<E>>) -> Result<Box<T>, Box<E>> {
    ensures result == input;
} by {
    step_until(statement(1).call(0).entry);
    have values == statement(0).call(0).result;
    have vec::len(values) == 0u64;
    step_until(statement(2).call(0).entry);
    have vec::len(values) == 1u64;
    have vec::get(values, 0u64) == input;
    have 0u64 < vec::len(values);
    step();
    have vec::len(values) == vec::len(at(statement(2).call(0).entry, values)) - 1;
    have statement(2).call(0).result == Option<Result<Box<T>, Box<E>>>::Some(vec::get(at(statement(2).call(0).entry, values), vec::len(values)));
    have vec::len(values) == 0u64;
    have statement(2).call(0).result == Option<Result<Box<T>, Box<E>>>::Some(input);
    have statement(2).call(0).result != Option<Result<Box<T>, Box<E>>>::None;
    step_until(function.exit);
}

// The error payload can itself be an enum with an empty variant.
fn owned_variants::drop_nested<T, E>(input: Result<Box<T>, Option<Box<E>>>) {
    requires match input { Result::Ok(b) => Destruct::ready<T>(*b), Result::Err(o) => true };
    requires forall (b: Box<E>) {
        input == Result<Box<T>, Option<Box<E>>>::Err(Option<Box<E>>::Some(b)) implies Destruct::ready<E>(*b)
    };
} by {
    match input {
        Result::Ok(b) => {
            unfold(Result<Box<T>, Option<Box<E>>>(input));
            unfold(Box<T>(b));
            step_until(function.exit);
        },
        Result::Err(o) => {
            unfold(Result<Box<T>, Option<Box<E>>>(input));
            match o {
                Option::None => {
                    unfold(Option<Box<E>>(o));
                    step_until(function.exit);
                },
                Option::Some(b) => {
                    unfold(Option<Box<E>>(o));
                    unfold(Box<E>(b));
                    instantiate(forall (p: Box<E>) {
                        input == Result<Box<T>, Option<Box<E>>>::Err(Option<Box<E>>::Some(p)) implies Destruct::ready<E>(*p)
                    }, b);
                    have Destruct::ready<E>(*b) by {
                        apply(input == Result<Box<T>, Option<Box<E>>>::Err(Option<Box<E>>::Some(b)) implies Destruct::ready<E>(*b));
                    }
                    step_until(function.exit);
                },
            }
        },
    }
}

// Moving through the box changes both the field type and its resource.
fn owned_variants::unbox<T, E>(input: Result<Box<T>, Box<E>>) -> Result<T, E> {
    ensures forall (p: Box<T>) { input == Result<Box<T>, Box<E>>::Ok(p) implies result == Result<T, E>::Ok(old(*p)) };
    ensures forall (p: Box<E>) { input == Result<Box<T>, Box<E>>::Err(p) implies result == Result<T, E>::Err(old(*p)) };
} by {
    match input {
        Result::Ok(b) => {
            unfold(Result<Box<T>, Box<E>>(input));
            unfold(Box<T>(b));
            step_until(function.exit);
            have result == Result<T, E>::Ok(old(*b));
            fold(Result<T, E>(result));
        },
        Result::Err(e) => {
            unfold(Result<Box<T>, Box<E>>(input));
            unfold(Box<E>(e));
            step_until(function.exit);
            have result == Result<T, E>::Err(old(*e));
            fold(Result<T, E>(result));
        },
    }
}

fn owned_variants::box_both<T, E>(input: Result<T, E>) -> Result<Box<T>, Box<E>> {
    ensures forall (v: T) {
        input == Result<T, E>::Ok(v) implies exists (p: Box<T>) {
            result == Result<Box<T>, Box<E>>::Ok(p) and *p == v
        }
    };
    ensures forall (e: E) {
        input == Result<T, E>::Err(e) implies exists (p: Box<E>) {
            result == Result<Box<T>, Box<E>>::Err(p) and *p == e
        }
    };
} by {
    match input {
        Result::Ok(v) => {
            unfold(Result<T, E>(input));
            step_until(function.exit);
            have forall (x: T) {
                input == Result<T, E>::Ok(x) implies exists (p: Box<T>) {
                    result == Result<Box<T>, Box<E>>::Ok(p) and *p == x
                }
            } by {
                intro(y) {
                    intro() { witness(call(Box::new<T>, 0).result); }
                }
            }
        },
        Result::Err(e) => {
            unfold(Result<T, E>(input));
            step_until(function.exit);
            have forall (x: E) {
                input == Result<T, E>::Err(x) implies exists (p: Box<E>) {
                    result == Result<Box<T>, Box<E>>::Err(p) and *p == x
                }
            } by {
                intro(y) {
                    intro() { witness(call(Box::new<E>, 0).result); }
                }
            }
        },
    }
}

fn owned_variants::swap<T, E>(left: &mut Result<Box<T>, Box<E>>, right: &mut Result<Box<T>, Box<E>>) {
    ensures *left == old(*right);
    ensures *right == old(*left);
}

fn owned_variants::is_ok<T, E>(input: &Result<Box<T>, Box<E>>) -> bool {
    ensures result == match *input { Result::Ok(v) => true, Result::Err(e) => false };
    ensures *input == old(*input);
}

fn owned_variants::drop_word(input: owned_variants::Word) {
} by {
    match input {
        owned_variants::Word::Narrow(r) => {
            unfold(owned_variants::Word(input));
            unfold(Box<u32>(r));
            step_until(function.exit);
        },
        owned_variants::Word::Wide(b) => {
            unfold(owned_variants::Word(input));
            unfold(Box<u64>(b));
            step_until(function.exit);
        },
    }
}
