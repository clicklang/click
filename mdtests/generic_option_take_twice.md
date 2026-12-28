# Taking twice distinguishes Some(None) from None

This pure relation records the value clauses of a slot operation. The
second theorem instantiates the first at another option with a still
abstract payload. Neither theorem grants permission to use the payload.

```click
import click::option;

// The value clauses of take, independent of storage and ownership.
predicate took<T>(before: Option<T>, returned: Option<T>, after: Option<T>) {
    returned == before and after == Option<T>::None
}

theorem take_twice<T>(before: Option<T>, first: Option<T>, middle: Option<T>,
                      second: Option<T>, last: Option<T>) {
    requires took(before, first, middle);
    requires took(middle, second, last);
    ensures first == before and second == Option<T>::None and last == Option<T>::None by {
        reveal(took(before, first, middle));
        reveal(took(middle, second, last));
        close();
    }
}

// A full slot containing an empty option differs from an empty slot.
theorem nested<T>(first: Option<Option<T>>, middle: Option<Option<T>>,
                  second: Option<Option<T>>, last: Option<Option<T>>) {
    requires took(Option<Option<T>>::Some(Option<T>::None), first, middle);
    requires took(middle, second, last);
    ensures first == Option<Option<T>>::Some(Option<T>::None)
        and second == Option<Option<T>>::None by {
        apply(take_twice(Option<Option<T>>::Some(Option<T>::None), first, middle, second, last));
        close();
    }
}
```

```expect
pass
```
