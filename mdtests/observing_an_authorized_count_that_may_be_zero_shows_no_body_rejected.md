# Observing an authorized count that may be zero shows no body

Without the authority, `observe(count of member(p))` says something only where
`count` is known to be positive.

```c filename=t.c
int first(int *p, int count) {
    return *p;
}
```

```click
verifying "t.c";
authorized resource member(p: int32*) {
    owns *p;
}
int32 first(int32* p, int32 count) {
    requires 0 <= count;
    owns count of member(p);
    ensures 0 == 0;
} by {
    observe(count of member(p));
    step_until(function.exit);
    close();
}
```

```expect
fail: observe
```
