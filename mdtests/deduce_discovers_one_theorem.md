# `deduce` discovers a single theorem application

The listed facts restrict hypotheses, while available verified theorems are
reasoning rules. A theorem argument can come from the goal or from a listed fact that
matches a theorem requirement.

```click
function shifted(x: Integer) -> Integer { x + 7 }

theorem shifted_bound(x: Integer) {
    requires 0 <= x;
    ensures 7 <= shifted(x) by { reveal(shifted(x)); close(); }
}

theorem use_bound(value: Integer) {
    requires 0 <= value;
    ensures 7 <= shifted(value) by {
        deduce(0 <= value);
    }
}

predicate bounded_by(x: int32, limit: int32) { x <= limit and limit <= 10 }
predicate small(x: int32) { x <= 10 }

theorem bounded_is_small(x: int32, limit: int32) {
    requires bounded_by(x, limit);
    ensures small(x) by {
        reveal(bounded_by(x, limit));
        reveal(small(x));
        have x <= 10 by {
            deduce(x <= limit, limit <= 10);
        }
        close();
    }
}

theorem use_hidden_limit(a: int32, b: int32) {
    requires bounded_by(a, b);
    ensures small(a) by { deduce(bounded_by(a, b)); }
}
```

```expect
pass
```
