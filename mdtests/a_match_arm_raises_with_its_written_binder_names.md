# A match arm raises with its written binder names

Unfolding `width` holds a fact whose match arm binds `left` and `right`. Raised
back to Surface syntax, the arm keeps those names, `Shape::Pair(left, right)`,
rather than generated ones. In `shadowed` a parameter is already spelled
`left`, so that binder takes a fresh name and `right` keeps its own; the
raised fact still lowers back to the same term.

```click
spec enum Shape { Dot, Pair(int32, int32) }

function width(shape: Shape) -> int32 {
    match shape {
        Shape::Dot => 0,
        Shape::Pair(left, right) => right,
    }
}

theorem width_from_match(shape: Shape) {
    requires match shape { Shape::Dot => 0, Shape::Pair(left, right) => right } == 3;
    ensures width(shape) == 3 by {
        reveal(width(shape)); rewrite(width(shape), ((match shape { Shape::Dot() => 0, Shape::Pair(left, right) => right }) as int32));
        close();
    }
}

theorem shadowed(shape: Shape, left: int32) {
    requires match shape { Shape::Dot => 0, Shape::Pair(a, b) => b } == 3;
    ensures width(shape) == 3 by {
        reveal(width(shape)); rewrite(width(shape), ((match shape { Shape::Dot() => 0, Shape::Pair(left, right) => right }) as int32));
        close();
    }
}
```

```expect
pass
```
