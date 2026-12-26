# An open resource is not separate from a nested body

`outer(p)` owns `*p` through `inner(p)`. With both open, neither is separate
from the bytes they share.

```c filename=nested_body.c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *p) { return differ(p, p); }
```

```click
verifying "nested_body.c";
resource inner(p: int32*) { owns *p; }
resource outer(p: int32*) { owns inner(p); }

int32 differ(int32* p, int32* q) {
    requires separate(memory(*p), memory(*q));
    ensures result == 0;
}

int32 f(int32* p) {
    owns outer(p);
    ensures result == 0;
} by {
    with(outer(p)) { with(inner(p)) { have separate(outer(p), memory(*p)); } }
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `separate(outer(p), memory(p[0..1]))`
```
