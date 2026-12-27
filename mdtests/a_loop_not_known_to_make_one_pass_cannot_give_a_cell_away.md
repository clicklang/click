# A loop not known to make one pass cannot give a cell away

The invariant lets `i` be negative, so another pass may follow and would need the
`*p` that this one moved into `buf(h)`.

```c filename=a_loop_not_known_to_make_one_pass_cannot_give_a_cell_away.c
struct s { int *d; };
void swallow(struct s *h, int *p);
int f(struct s *h, int *p) {
    int i = 0;
    while (i < 1) { i = i + 1; swallow(h, p); }
    return 0;
}
```

```click
verifying "a_loop_not_known_to_make_one_pass_cannot_give_a_cell_away.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p) {
    requires aligned(h, 8);
    owns buf(h);
    consumes *p;
    ensures result == 0;
} by {
    step(); step();
    loop { decreases 1 - i; invariant i <= 1; }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
