# A type parameter can forward distinct bounds and their parents

```click
bound Labeled<T> {}
bound Indexed<T> extends Labeled<T>, Packable<T> {}
bound SizedKey<T> {}

spec enum Direction { Backward, Still, Forward }
instance Labeled<Direction> {}
instance Indexed<Direction> {}
instance SizedKey<Direction> {}

function label<T: Labeled>(x: T) -> T { x }
function store<T: Packable>(x: T) -> any { pack(x) }

theorem labels<T: Labeled + SizedKey>(x: T) {
    ensures label(x) == x by {
        reveal(label<T>(x));
        close();
    }
}

theorem forwarded<U: Indexed + SizedKey>(x: U) {
    ensures tag(store(x)) == type(U) by {
        reveal(store(x));
        close();
    }
    ensures label<U>(x) == x by {
        apply(labels(x));
        close();
    }
}

theorem concrete(x: Direction) {
    ensures label(x) == x by {
        apply(forwarded<Direction>(x));
        close();
    }
}
```

```expect
pass
```
