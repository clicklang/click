# A rewritten `uint32` arm of a conditional keeps its type

Rewriting `x` by `x == 9u32` puts `9u32` in the arm, the literal the source
could have written. It once left a plain word there, which no Click spelling
lowers to, so `close()` could not state the goal. A call argument is the same.

```click
theorem sum(x: uint32, y: uint32, k: int32) {
    requires x == 9u32;
    ensures to_integer(k) + to_integer(if y == 8u32 { x } else { 3u32 }) <= to_integer(k) + 9 by {
        rewrite(x, 9u32);
        close();
    }
}

function same(v: uint32) -> uint32 { v }

theorem argument(x: uint32, k: int32) {
    requires x == 9u32;
    ensures to_integer(k) + to_integer(same(x)) >= to_integer(k) by {
        rewrite(x, 9u32);
        close();
    }
}

theorem nested(x: uint32, w: uint32, k: int32) {
    requires x == 9u32;
    ensures w == (if k == 1 { if k == 2 { x } else { 3u32 } } else { 4u32 })
        or w != (if k == 1 { if k == 2 { x } else { 3u32 } } else { 4u32 }) by {
        rewrite(x, 9u32);
        close();
    }
}
```

```expect
pass
```
