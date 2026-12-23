# An open resource does not keep a cell a call writes

The caller's own `requires *p == 4` does not survive a call that writes `*p`, even
though the resource the cell came from states no fact about it.

```c filename=an_open_resource_does_not_keep_a_cell_a_call_writes.c
void set(int *p) {
    *p = 7;
}

int f(int *p) {
    set(p);
    return *p;
}
```

```click
verifying "an_open_resource_does_not_keep_a_cell_a_call_writes.c";

resource cell(p: int32*) {
    owns *p;
}

void set(int32* p) {
    owns *p;
}

int32 f(int32* p) {
    requires *p == 4;
    owns cell(p);
    ensures result == 4;
} by {
    with(cell(p)) {
        step();
        step();
    }
    close();
}
```

```expect
fail: `p[0]` may have changed since earlier in this function
```
