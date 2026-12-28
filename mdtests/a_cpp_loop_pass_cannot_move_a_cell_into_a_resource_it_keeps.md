# A C++ loop pass cannot move a cell into a resource it keeps

The C++ form of `a_loop_pass_cannot_move_a_cell_into_a_resource_it_keeps.md`,
with the kept object behind a reference.

```cpp filename=mv.cpp function=f profile=normal_only
struct S { int *d; };
void swallow(S &h, int *p) noexcept;
int f(S &h, int *p) noexcept {
    int i = 0;
    while (i < 3) {
        i = i + 1;
        swallow(h, p);
    }
    return 0;
}
```

```click
verifying "mv.cpp";
resource buf(h: struct S*) { owns *h; owns h->d[0..1]; }
extern void swallow(S& h, int32* p) { consumes *p; owns buf(&h); ensures h.d == p; }
int32 f(S& h, int32* p) {
    owns buf(&h);
    owns *p;
    ensures result == 0;
} by {
    step();
    loop { decreases 3 - i; invariant 0 <= i and i <= 3; }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
