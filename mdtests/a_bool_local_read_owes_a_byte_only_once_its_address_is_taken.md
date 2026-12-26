# A `_Bool` local's read owes a byte only once its address is taken

Nothing but a `_Bool` store writes `seen`, so the loop says nothing about its
byte. `set` writes `o` through its address, so its loop states the byte.
`good` reads after a write whose byte the contract gives, and `again` after a
`_Bool` store that follows the byte write.

```c filename=local.c
void set(unsigned char *p) { *p = 1; }

int plain(int n) {
    _Bool seen = 0;
    int i = 0;
    while (i < n) {
        seen = 1;
        i = i + 1;
    }
    return seen;
}

int through(int n) {
    _Bool o = 0;
    int i = 0;
    while (i < n) {
        set((unsigned char *)&o);
        i = i + 1;
    }
    return o;
}

int good(_Bool o) {
    set((unsigned char *)&o);
    return o;
}

void any(unsigned char *p) { *p = 9; }

int again(void) {
    _Bool o = 0;
    any((unsigned char *)&o);
    o = 1;
    return o;
}
```

```click
verifying "local.c";

void set(uint8* p) {
    owns *p;
    ensures *p == 1u8;
}

int32 plain(int32 n) {
    ensures result <= 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i;
        maintain by {
            step_until(loop(0).back_edge);
            close();
        }
    }
    step_until(function.exit);
    close();
}

int32 through(int32 n) {
    ensures result <= 1;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i;
        invariant (&o as (uint8*))[0] <= 1u8;
        maintain by {
            step_until(loop(0).back_edge);
            close();
        }
    }
    step_until(function.exit);
    close();
}

int32 good(bool o) {
    ensures result <= 1;
}

void any(uint8* p) {
    owns *p;
    ensures 0 == 0;
}

int32 again() {
    ensures result == 1;
}
```

```expect
pass
```
