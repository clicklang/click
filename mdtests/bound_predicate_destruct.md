# The library's Destruct predicate works in pure Click

Only a Rust program gets compiler-selected instances. A Click datatype
can provide its own implementation. A concrete instance for
`Maybe<Flag>` can call a helper that uses the instance for `Flag` alone.

```click
import click::rust::destruct;

spec enum Flag { Set, Clear }
predicate set(x: Flag) { x == Flag::Set }
instance Destruct<Flag> { predicate ready = set; }

spec enum Maybe<T> { None, Some(T) }
predicate ready_if_present<T: Destruct>(m: Maybe<T>) {
    match m {
        Maybe::None => true,
        Maybe::Some(v) => Destruct::ready(v),
    }
}
predicate flag_ready(m: Maybe<Flag>) { ready_if_present(m) }
instance Destruct<Maybe<Flag>> { predicate ready = flag_ready; }

theorem forward<T: Destruct>(x: T) {
    requires Destruct::ready(x);
    ensures Destruct::ready<T>(x);
}

theorem selected(x: Flag) {
    requires set(x);
    ensures Destruct::ready<Flag>(x) by {
        apply(forward(x));
        close();
    }
}

theorem present(x: Flag) {
    requires set(x);
    ensures Destruct::ready<Maybe<Flag>>(Maybe::Some(x)) by {
        reveal(Destruct::ready<Maybe<Flag>>(Maybe::Some(x)));
        reveal(ready_if_present<Flag>(Maybe::Some(x)));
        close();
    }
}
```

```expect
pass
```
