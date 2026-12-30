# The library's Destruct predicate works in pure Click

Only a Rust program gets compiler-selected instances. A Click datatype
can provide its own implementation.

```click
import click::rust::destruct;

spec enum Flag { Set, Clear }
predicate set(x: Flag) { x == Flag::Set }
instance Destruct<Flag> { predicate ready = set; }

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
```

```expect
pass
```
