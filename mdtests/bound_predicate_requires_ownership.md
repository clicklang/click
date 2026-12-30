# Revealing a contract's preconditions grants no permissions

```c filename=read.c
int read(int *p) { return *p; }
int caller(int *p) { return read(p); }
```

```click
verifying "read.c";

bound Access<T> { predicate permitted(x: T); }
instance Access<int32*> { predicate permitted = requires(read); }

int read(int* p) {
    owns *p;
    ensures result == old(*p);
}

int caller(int* p) {
    requires Access::permitted(p);
    ensures result == 0;
} by {
    reveal(Access::permitted(p));
    step_until(function.exit);
}
```

```expect
fail: missing resource fact `owns p[0]`
```
