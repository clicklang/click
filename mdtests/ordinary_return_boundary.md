# Ordinary call results must be separate from retained folded owners

The same separation premise justifies a direct memory return and a folded
return with the same footprint.

```c filename=returns.c
void acquire(int *p);
void acquire_pair(int *p);
void direct(int *p) { acquire(p); }
void folded(int *p) { acquire_pair(p); }
```

```click
verifying "returns.c";

resource pair(p: int32*) { owns p[0..2]; }
resource tail(p: int32*) { owns p[2..3]; }

extern void acquire(int32* p) { produces p[0..2]; }
extern void acquire_pair(int32* p) { produces pair(p); }

void direct(int32* p) {
    owns tail(p);
    requires separate(memory(p[0..2]), tail(p));
    produces p[0..2];
} by {
    step() by { close(); }
    step();
    close();
}

void folded(int32* p) {
    owns tail(p);
    requires separate(memory(p[0..2]), tail(p));
    produces pair(p);
} by {
    step() by { close(); }
    step();
    close();
}
```

```expect
pass
```
