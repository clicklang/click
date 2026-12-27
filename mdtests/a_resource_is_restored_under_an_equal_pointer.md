# A resource is restored under an equal pointer

`set` owns the inner box as `buf(*h)` and writes it through `p`, which its
contract says is the same pointer. Opening `buf(p)` and restoring it names the
held resource either way: `*h == p` equates the two pointers' bounds with
their addresses, so the member `p->d` is inside the object `*h` designates.
`refold` unfolds under one name and folds under the other. The refused
companion is `a_resource_is_not_restored_under_an_equal_address.md`.

```c filename=a_resource_is_restored_under_an_equal_pointer.c
struct s { int *d; int n; };
void set(struct s **h, struct s *p) { p->n = 2; }
int refold(struct s **h, struct s *p) { return p->d[0]; }
```

```click
verifying "a_resource_is_restored_under_an_equal_pointer.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..1]; }
resource top(h: struct s**) { owns *h; owns buf(*h); }
void set(struct s** h, struct s* p) {
    owns top(h);
    requires *h == p;
} by {
    with (top(h)) {
        with (buf(p)) { step(); have *h == p by close(); }
    }
    step_until(function.exit);
    close();
}
int32 refold(struct s** h, struct s* p) {
    owns *h;
    owns buf(*h);
    requires *h == p;
    ensures 0 == 0;
} by { unfold(buf(*h)); step(); fold(buf(p)); close(); }
```

```expect
pass
```
