# A predicate in a generic guard observes the selected instance's memory

After the store, the original fact about `*p` cannot justify the guard.

```c filename=clear.c
void clear(int *p) { *p = 0; }
```

```click
verifying "clear.c";

bound Release<T> { predicate allowed(x: T); }
predicate positive(p: int32*) { *p > 0 }
instance Release<int32*> { predicate allowed = positive; }

predicate permitted<T: Release>(x: T) {
    (if Release::allowed(x) { true } else { false }) == true
}

void clear(int* p) {
    owns *p;
    requires permitted<int32*>(p);
    ensures permitted<int32*>(p);
}
```

```expect
fail: `ensures permitted<int32*>(p)` failed
```
