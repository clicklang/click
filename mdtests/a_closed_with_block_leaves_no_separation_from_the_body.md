# A closed `with` block leaves no separation from the body

The block does nothing. After it, `cell(p)` still owns `*p`, and what was
observed while its body was open does not make the two separate.

```c filename=closed_body.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *p) { return differ(p, p); }
```

```click
verifying "closed_body.c";
resource cell(p: int32*) { owns *p; }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 f(int32* p) {
    owns cell(p);
    ensures result == 0;
} by {
    with(cell(p)) { }
    have separate(cell(p), memory(*p));
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(cell(p), memory(p[0..1]))`
```
