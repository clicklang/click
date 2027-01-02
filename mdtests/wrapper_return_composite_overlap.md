# A folded output through a wrapper cannot overlap a retained cell

```c filename=pair.c
void acquire(int *p);
void relay(int *p) { acquire(p); }
void duplicate(int *p) { relay(p); }
```

```click
verifying "pair.c";
resource pair(p: int32*) { owns p[0..2]; }
extern void acquire(int32* p) { produces pair(p); }

void relay(int32* p) { produces pair(p); } by { step(); step(); close(); }

void duplicate(int32* p) {
    owns p[1];
    produces pair(p);
} by {
    step();
    step();
    close();
}
```

```expect
fail: a call cannot produce memory still held by its caller
```
