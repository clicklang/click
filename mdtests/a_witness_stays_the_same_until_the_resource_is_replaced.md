# a reopened resource has the same witness until something replaces it

Closing `h(n, w)` and opening it again finds the same cell, also across a call
that does not touch it. An open resource can be closed after a call or a branch.
A `fold` may take the one child the proof holds, and opening the resource again
finds that child.

```c filename=witness_kept.c
void other(int *p) { *p = 1; }

int across_call(unsigned long *n, unsigned long w, int *p) {
    unsigned long a;
    unsigned long b;
    a = n[1];
    other(p);
    b = n[1];
    if (a == b) return 1;
    return 0;
}

unsigned long open_across_call(unsigned long *n, unsigned long w, int *p) {
    unsigned long a;
    a = n[1];
    other(p);
    return a;
}

unsigned long open_across_branch(unsigned long *n, unsigned long w, int *p, int c) {
    unsigned long a;
    a = n[1];
    if (c) { *p = 1; } else { *p = 2; }
    return a;
}

void take_child(int w, int *q) { }
```

```click
resource h(n: uint64*, w: uint64) {
    owns n[0..2];
    let cell: int32* where w == address(cell) + n[0] and n[1] == address(cell);
}

resource item(p: int32*) {
    owns *p;
}

resource holder(w: int32) {
    let c: int32* where 0 <= w;
    owns item(c);
}

verifying "witness_kept.c";

void other(int32* p) {
    owns *p;
}

int32 across_call(uint64* n, uint64 w, int32* p) {
    owns h(n, w);
    owns *p;
    ensures result == 1;
} by {
    step();
    step();
    unfold(h(n, w));
    step();
    fold(h(n, w));
    step(other);
    unfold(h(n, w));
    step();
    fold(h(n, w));
    have a == b by close();
    step_until(function.exit);
    close();
}

uint64 open_across_call(uint64* n, uint64 w, int32* p) {
    owns h(n, w);
    owns *p;
} by {
    step();
    unfold(h(n, w));
    step();
    step(other);
    fold(h(n, w));
    step_until(function.exit);
    close();
}

uint64 open_across_branch(uint64* n, uint64 w, int32* p, int32 c) {
    owns h(n, w);
    owns *p;
} by {
    step();
    unfold(h(n, w));
    step();
    branch {
        true => { step(); }
        false => { step(); }
    }
    fold(h(n, w));
    step_until(function.exit);
    close();
}

void take_child(int32 w, int32* q) {
    requires w == 1;
    consumes item(q);
    produces holder(w);
} by {
    fold(holder(w));
    let { c: b } = unfold(holder(w));
    have b == q by close();
    fold(holder(w));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
