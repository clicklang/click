# Find a matching premise inside a named conjunction

The first two theorems have the right conclusion but require an unavailable
predicate. The third needs a fact supplied by the named conjunction.

```click
predicate small(x: int32) { x <= 10 }
predicate tiny(x: int32) { x <= 7 }
predicate other(x: int32) { x <= 1 }

theorem first(x: int32) {
    requires other(x);
    ensures small(x) by { reveal(other(x)); reveal(small(x)); close(); }
}

theorem second(x: int32) {
    requires 0 <= x and other(x);
    ensures small(x) by { reveal(other(x)); reveal(small(x)); close(); }
}

theorem useful(x: int32) {
    requires tiny(x);
    ensures small(x) by { reveal(tiny(x)); reveal(small(x)); close(); }
}

theorem test(x: int32) {
    requires 0 <= x and tiny(x);
    ensures small(x) by {
        have h: 0 <= x and tiny(x);
        deduce(h);
    }
}
```

```expect
pass
```
