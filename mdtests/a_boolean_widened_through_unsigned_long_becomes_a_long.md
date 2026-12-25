# A boolean widened through unsigned long becomes a long

A `_Bool` converted to `unsigned long` and then, by the assignment or the
return, to `long` is 0 or 1 in each.

```c filename=widen.c
long returned(_Bool c) { return (unsigned long)c; }
long assigned(_Bool c) { long a; a = (unsigned long)c; return a; }
long through_a_local(_Bool c) { unsigned long u = c; long a = u; return a; }
```

```click
verifying "widen.c";

int64 returned(bool c) {
    ensures c implies result == 1i64;
    ensures not c implies result == 0i64;
}
int64 assigned(bool c) {
    ensures c implies result == 1i64;
    ensures not c implies result == 0i64;
}
int64 through_a_local(bool c) {
    ensures 0i64 <= result and result <= 1i64;
}
```

```expect
pass
```
