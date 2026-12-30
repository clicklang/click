# A predicate implementation can use the preconditions of a program function

Only the two `requires` clauses describe `Access::permitted`. Calling `read`
also requires ownership of the cell.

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
    requires *p > 0;
    requires *p < 100;
    ensures result == old(*p);
}

int caller(int* p) {
    owns *p;
    requires Access::permitted<int32*>(p);
    ensures result > 0;
    ensures result < 100;
} by {
    reveal(Access::permitted(p));
    have *p > 0;
    have *p < 100;
    step_until(function.exit);
    have result == old(*p);
}
```

```expect
pass
```
