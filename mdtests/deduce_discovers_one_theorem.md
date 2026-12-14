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

theorem use_named_limit(a: int32, b: int32) {
    requires bounded_by(a, b);
    ensures small(a) by {
        have h: bounded_by(a, b);
        deduce(h);
    }
}

theorem use_grouped_evidence(a: int32, b: int32) {
    requires 0 <= a and bounded_by(a, b);
    ensures small(a) by { deduce(0 <= a and bounded_by(a, b)); }
}

predicate in_range(x: int32) { 0 <= x and x <= 10 }

theorem range_from_bound(x: int32, limit: int32) {
    requires 0 <= x and bounded_by(x, limit);
    ensures in_range(x) by {
        reveal(bounded_by(x, limit));
        reveal(in_range(x));
        have x <= 10 by { deduce(x <= limit, limit <= 10); }
        close();
    }
}

theorem use_separate_evidence(a: int32, b: int32) {
    requires bounded_by(a, b);
    requires 0 <= a;
    ensures in_range(a) by { deduce(bounded_by(a, b), 0 <= a); }
}
```

```expect
pass
```
