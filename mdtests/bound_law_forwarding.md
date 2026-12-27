# A parent law can be forwarded and two slots can name one concrete instance

```click
bound Shared<T> {
    function copy(x: T) -> T;
    law preserves(x: T, y: T) {
        requires x == y;
        ensures copy(x) == y;
    }
}
bound Child<T> extends Shared<T> {}

function copy32(x: int32) -> int32 { x }
theorem preserve32(a: int32, b: int32) {
    requires a == b;
    ensures copy32(a) == b by {
        reveal(copy32(a));
        close();
    }
}
instance Shared<int32> {
    function copy = copy32;
    law preserves = preserve32;
}
instance Child<int32> {}

theorem pair<L: Child, R: Shared>(x: L, y: R) {
    ensures Shared::copy(x) == x by {
        apply(Shared::preserves(x, x));
        close();
    }
    ensures Shared::copy(y) == y by {
        apply(Shared::preserves<R>(y, y));
        close();
    }
}
theorem client(a: int32, b: int32) {
    ensures copy32(a) == a by { apply(pair(a, b)); close(); }
    ensures copy32(b) == b by { apply(Shared::preserves(b, b)); close(); }
}
```

```expect
pass
```
