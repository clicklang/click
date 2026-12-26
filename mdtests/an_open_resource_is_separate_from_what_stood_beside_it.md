# An open resource is separate from what stood beside it

What the state held beside `cell(p)` before `with` opened it is no part of
its body, so the open `cell(p)` is separate from it. A neighbour opened in the
block has its bytes separated through the neighbour itself.

```c filename=beside.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int memory_beside(int *p, int *q) { return differ(p, q); }
int folded_beside(int *p, int *q) { return differ(p, q); }
```

```click
verifying "beside.c";
resource cell(p: int32*) { owns *p; }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 memory_beside(int32* p, int32* q) {
    owns cell(p);
    owns *q;
    ensures result == 0;
} by {
    with(cell(p)) { have separate(cell(p), memory(*q)); }
    have separate(memory(*p), memory(*q));
    step_until(function.exit);
    close();
}

int32 folded_beside(int32* p, int32* q) {
    owns cell(p);
    owns cell(q);
    ensures result == 0;
} by {
    with(cell(p)) {
        have separate(cell(p), cell(q));
        with(cell(q)) {
            have separate(cell(p), cell(q));
            have separate(cell(p), memory(*q));
        }
    }
    have separate(memory(*p), memory(*q));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
