# A bound predicate observes the state at the call

```c filename=clear.c
void clear(int *p) {
    *p = 0;
}
```

```click
verifying "clear.c";

bound Release<T> { predicate allowed(x: T); }
predicate positive(p: int32*) { *p > 0 }
instance Release<int32*> { predicate allowed = positive; }

void clear(int* p) {
    owns *p;
    requires Release::allowed<int32*>(p);
    ensures not Release::allowed(p) by {
        step_until(function.exit);
        have *p == 0;
        have not (*p > 0);
        reveal(Release::allowed<int32*>(p));
        have not positive(p) by {
            if positive(p) {
                have *p > 0;
                have false;
                close();
            } else {
                close();
            }
        }
        close();
    }
}
```

```expect
pass
```
