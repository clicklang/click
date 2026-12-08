# nested algebraic datatype fields

Nested algebraic fields remain symbolic values. This covers both a field whose
declaration names another datatype and a generic field instantiated with an
algebraic type.

```click
spec enum Maybe<T> {
    None,
    Some(T),
}

spec enum Envelope<T> {
    Missing,
    Present(Maybe<T>),
}

spec enum Holder<T> {
    Hold(T),
}

function wrap_nested(value: int32) -> Envelope<int32> {
    Envelope<int32>::Present(Maybe<int32>::Some(value))
}

function flatten_nested(envelope: Envelope<int32>) -> Maybe<int32> {
    match envelope {
        Envelope::Missing => Maybe<int32>::None,
        Envelope::Present(maybe) => maybe,
    }
}

function value_or_nested(envelope: Envelope<int32>, fallback: int32) -> int32 {
    match envelope {
        Envelope::Missing => fallback,
        Envelope::Present(maybe) => match maybe {
            Maybe::None => fallback,
            Maybe::Some(value) => value,
        },
    }
}

function rebuild_nested(envelope: Envelope<int32>) -> Envelope<int32> {
    match envelope {
        Envelope::Missing => Envelope<int32>::Missing,
        Envelope::Present(maybe) => Envelope<int32>::Present(maybe),
    }
}

function hold_maybe(maybe: Maybe<int32>) -> Holder<Maybe<int32>> {
    Holder<Maybe<int32>>::Hold(maybe)
}

function release_maybe(holder: Holder<Maybe<int32>>) -> Maybe<int32> {
    match holder {
        Holder::Hold(maybe) => maybe,
    }
}

theorem nested_constructors_reduce(value: int32, fallback: int32) {
    ensures flatten_nested(wrap_nested(value)) == Maybe<int32>::Some(value) by {
        reveal(flatten_nested(wrap_nested(value))); rewrite(flatten_nested(wrap_nested(value)), match wrap_nested(value) { Envelope::Missing() => Maybe<int32>::None(), Envelope::Present(maybe) => maybe });
        reveal(wrap_nested(value)); rewrite(wrap_nested(value), Envelope<int32>::Present(Maybe<int32>::Some(value)));
        close();
    }
    ensures value_or_nested(wrap_nested(value), fallback) == value by {
        reveal(value_or_nested(wrap_nested(value), fallback)); rewrite(value_or_nested(wrap_nested(value), fallback), ((match wrap_nested(value) { Envelope::Missing() => fallback, Envelope::Present(maybe) => match maybe { Maybe::None() => fallback, Maybe::Some(value) => value } }) as int32));
        reveal(wrap_nested(value)); rewrite(wrap_nested(value), Envelope<int32>::Present(Maybe<int32>::Some(value)));
        close();
    }
}

theorem nested_symbolic_reconstruction(envelope: Envelope<int32>) {
    ensures rebuild_nested(envelope) == envelope by {
        reveal(rebuild_nested(envelope)); rewrite(rebuild_nested(envelope), match envelope { Envelope::Missing() => Envelope<int32>::Missing(), Envelope::Present(maybe) => Envelope<int32>::Present(maybe) });
        close();
    }
}

theorem algebraic_type_argument_round_trip(maybe: Maybe<int32>) {
    ensures release_maybe(hold_maybe(maybe)) == maybe by {
        reveal(release_maybe(hold_maybe(maybe))); rewrite(release_maybe(hold_maybe(maybe)), match hold_maybe(maybe) { Holder::Hold(maybe) => maybe });
        reveal(hold_maybe(maybe)); rewrite(hold_maybe(maybe), Holder<Maybe<int32>>::Hold(maybe));
        close();
    }
}
```

```expect
pass
```
