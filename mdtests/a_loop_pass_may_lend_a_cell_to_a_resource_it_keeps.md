# A loop pass may lend a cell to a resource it keeps

Each pass moves `*p` into `buf(h)` and takes it out again, so it ends with both.

```c filename=a_loop_pass_may_lend_a_cell_to_a_resource_it_keeps.c
struct s { int *d; };
void swallow(struct s *h, int *p);
void spit(struct s *h, int *p);
int f(struct s *h, int *p) {
    int i = 0;
    while (i < 3) { i = i + 1; swallow(h, p); spit(h, p); }
    return 0;
}
```

```click
verifying "a_loop_pass_may_lend_a_cell_to_a_resource_it_keeps.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
extern void spit(struct s* h, int32* p) { owns buf(h); requires h->d == p; produces *p; ensures h->d != p; }
int32 f(struct s* h, int32* p) {
    requires aligned(h, 8);
    owns buf(h);
    owns *p;
    ensures 0 == 0;
} by {
    step(); step();
    loop { decreases 3 - i; invariant 0 <= i and i <= 3; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
