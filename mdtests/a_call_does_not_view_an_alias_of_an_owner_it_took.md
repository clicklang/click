# A call does not view an alias of an owner it took

`copy` takes all of `a[0..n]` and `b[0..n]`, each of which `f` owns as one range.
It also views `c[0..n]`, and `c` is `b`, so nothing is left to view.

```c filename=a_call_does_not_view_an_alias_of_an_owner_it_took.c
void copy(int *d, int *e, int *s, int n);
void f(int *a, int *b, int *c, int n) { copy(a, b, c, n); }
```

```click
verifying "a_call_does_not_view_an_alias_of_an_owner_it_took.c";

extern void copy(int32* d, int32* e, int32* s, int32 n) {
    requires 0 <= n;
    owns d[0..n];
    owns e[0..n];
    views s[0..n];
}

void f(int32* a, int32* b, int32* c, int32 n) {
    requires 1 <= n;
    requires b == c;
    owns a[0..n];
    owns b[0..n];
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: cannot prepare the call's borrow for `views c[0..n]`. A required resource overlaps a live borrow.
```
