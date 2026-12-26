# An open resource is not separate from its own body

`with(cell(p))` exposes `*p` and keeps `cell(p)` listed until the block ends.
Those are two descriptions of the same bytes, never two owners, so the block
gives no separation between them. `differ(p, p)` returns 1.

```c filename=open_body.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *p) { return differ(p, p); }
```

```click
verifying "open_body.c";
resource cell(p: int32*) { owns *p; }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 f(int32* p) {
    owns cell(p);
    ensures result == 0;
} by {
    with(cell(p)) { have separate(cell(p), memory(*p)); }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(cell(p), memory(p[0..1]))`
```
