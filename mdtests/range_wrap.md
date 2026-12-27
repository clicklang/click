# The same proof of wrapping cancellation specializes independently on two binders

```click
import click::range;

theorem pair<A: IntRange, B: IntRange>(x: A, y: A, a: B, b: B) {
    ensures range::wrapping_sub(range::wrapping_add(x, y), y) == x by {
        apply(range::add_sub_cancel(x, y));
        close();
    }
    ensures range::wrapping_sub(range::wrapping_add(a, b), b) == a by {
        apply(range::add_sub_cancel<B>(a, b));
        close();
    }
}

theorem same_or_different(x: int8, y: int8, a: uint64, b: uint64) {
    ensures range::wrapping_sub<int8>(range::wrapping_add<int8>(x, y), y) == x by {
        apply(pair<int8, int8>(x, y, y, x));
        close();
    }
    ensures range::wrapping_sub<uint64>(range::wrapping_add<uint64>(a, b), b) == a by {
        apply(pair(x, y, a, b));
        close();
    }
}
```

```expect
pass
```
