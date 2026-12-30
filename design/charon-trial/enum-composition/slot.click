import click::rust::vec;

verifying "slot.rs";

fn enum_composition::collect<A, B>(items: Vec<Option<Box<A>>>) -> enum_composition::Batch<A, B> {
    ensures result == enum_composition::Batch<A, B>::Items(items);
} by {
    step_until(function.exit);
    have result == enum_composition::Batch<A, B>::Items(items);
    fold(enum_composition::Batch<A, B>(result));
}

fn enum_composition::unpack<T, E>(input: enum_composition::Batch<T, E>) -> Result<Vec<Option<Box<T>>>, Box<E>> {
    ensures result == match input {
        enum_composition::Batch::Items(v) => Result<Vec<Option<Box<T>>>, Box<E>>::Ok(v),
        enum_composition::Batch::Error(e) => Result<Vec<Option<Box<T>>>, Box<E>>::Err(e),
    };
} by {
    match input {
        enum_composition::Batch::Items(v) => {
            unfold(enum_composition::Batch<T, E>(input));
            step_until(function.exit);
            fold(Result<Vec<Option<Box<T>>>, Box<E>>(result));
        },
        enum_composition::Batch::Error(e) => {
            unfold(enum_composition::Batch<T, E>(input));
            step_until(function.exit);
            fold(Result<Vec<Option<Box<T>>>, Box<E>>(result));
        },
    }
}

fn enum_composition::dispose<T, E>(input: enum_composition::Envelope<T, E>) {
} by {
    match input {
        enum_composition::Envelope::Many(batch) => {
            unfold(enum_composition::Envelope<T, E>(input));
            match batch {
                enum_composition::Batch::Items(v) => {
                    unfold(enum_composition::Batch<E, T>(batch));
                    step_until(function.exit);
                },
                enum_composition::Batch::Error(e) => {
                    unfold(enum_composition::Batch<E, T>(batch));
                    unfold(Box<T>(e));
                    step_until(function.exit);
                },
            }
        },
        enum_composition::Envelope::Maybe(slot) => {
            unfold(enum_composition::Envelope<T, E>(input));
            match slot {
                Option::None => {
                    unfold(Option<Box<T>>(slot));
                    step_until(function.exit);
                },
                Option::Some(b) => {
                    unfold(Option<Box<T>>(slot));
                    unfold(Box<T>(b));
                    step_until(function.exit);
                },
            }
        },
        enum_composition::Envelope::One(r) => {
            unfold(enum_composition::Envelope<T, E>(input));
            match r {
                Result::Ok(b) => {
                    unfold(Result<Box<T>, Box<E>>(r));
                    unfold(Box<T>(b));
                    step_until(function.exit);
                },
                Result::Err(e) => {
                    unfold(Result<Box<T>, Box<E>>(r));
                    unfold(Box<E>(e));
                    step_until(function.exit);
                },
            }
        },
        enum_composition::Envelope::Tagged(w) => {
            match w {
                enum_composition::Tagged::Tagged(b, tag) => {
                    unfold(enum_composition::Envelope<T, E>(input));
                    unfold(Box<T>(b));
                    step_until(function.exit);
                },
            }
        },
        enum_composition::Envelope::Queued(w) => {
            match w {
                enum_composition::Tagged::Tagged(v, tag) => {
                    unfold(enum_composition::Envelope<T, E>(input));
                    step_until(function.exit);
                },
            }
        },
        enum_composition::Envelope::Empty => {
            unfold(enum_composition::Envelope<T, E>(input));
            step_until(function.exit);
        },
    }
}

fn enum_composition::pack<T>(w: enum_composition::Tagged<T>) -> Option<enum_composition::Tagged<T>> {
    ensures result == Option<enum_composition::Tagged<T>>::Some(enum_composition::Tagged<T>::Tagged(w.value, w.tag));
} by {
    step_until(function.exit);
    fold(Option<enum_composition::Tagged<T>>(result));
}

fn enum_composition::take<T>(input: Option<enum_composition::Tagged<T>>) -> Option<T> {
    ensures result == match input {
        Option::Some(w) => match w {
            enum_composition::Tagged::Tagged(x, tag) => Option<T>::Some(x),
        },
        Option::None => Option<T>::None,
    };
} by {
    match input {
        Option::Some(w) => {
            unfold(Option<enum_composition::Tagged<T>>(input));
            match w {
                enum_composition::Tagged::Tagged(x, tag) => {
                    step_until(function.exit);
                    fold(Option<T>(result));
                },
            }
        },
        Option::None => {
            unfold(Option<enum_composition::Tagged<T>>(input));
            step_until(function.exit);
            fold(Option<T>(result));
        },
    }
}
