# A binder that reuses the anchor's name hides it

Inside the fold, `p` is the accumulator, not the parameter whose population
the body holds authority for. Its count is not covered by that authority.

```click
authorized resource item(p: int32*) {}

resource sized(p: int32*) {
    owns authority(item(p));
    fact (0..1).fold(0, |p, k| { count(item(p)) }) == 0;
}

theorem unused() {
    ensures 0 == 0;
}
```

```expect
fail: resource `sized` fact reads `count(item(p))`, but its body does not own the authority for that population
```
