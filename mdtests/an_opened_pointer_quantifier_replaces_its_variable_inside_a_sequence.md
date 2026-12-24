# An opened pointer quantifier replaces its variable inside a sequence

Both premises always hold, and nothing is known about `a`. Opening either
quantifier used to keep its bound variable inside the sequence `[r]`, so the
pointer `obtain` names discharged the guard at `a`, and any two pointers were
equal.

```click
theorem any_pointer_is_p(p: int32*, a: int32*) {
    requires exists (r: int32*) { [r] == [p] };
    requires forall (r: int32*) { [r] == [p] implies r == p };
    ensures a == p by {
        let w = obtain(exists (r: int32*) { [r] == [p] });
        instantiate(forall (r: int32*) { [r] == [p] implies r == p }, a);
        close();
    }
}
```

```expect
fail: could not establish `a == p`
```
