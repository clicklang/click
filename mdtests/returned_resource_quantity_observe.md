# A positive count exposes a returned pair of fields

The caller learns that the count is positive only after the call. The
count applies to a resource that owns two separate fields. `observe`
can use the bound supplied by the bundle itself.

```c filename=transfer.c
struct pair { int left; int right; };
void pass(struct pair *p, int n) { }
int caller(struct pair *p, int n) {
    pass(p, n);
    if (n > 0) { return p->right; }
    return 0;
}
```

```click
verifying "transfer.c";
resource record(p: struct pair*) { owns p->left; owns p->right; }
resource bundle(p: struct pair*, n: int32) { owns n of record(p); }

void pass(struct pair* p, int32 n) {
    owns bundle(p, n);
}
int32 caller(struct pair* p, int32 n) {
    owns bundle(p, n);
    ensures n > 0 implies result == p->right;
    ensures n <= 0 implies result == 0;
} by {
    step();
    if (n > 0) {
        unfold(bundle(p, n));
        observe(n of record(p));
        step_until(function.exit);
        fold(bundle(p, n));
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
