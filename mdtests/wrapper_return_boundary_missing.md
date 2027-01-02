# A verified wrapper must preserve the external call’s separation obligation

```c filename=duplicate.c
void acquire(int *p);
void relay(int *p) { acquire(p); }
void duplicate(int *p) { relay(p); }
```

```click
verifying "duplicate.c";
resource pair(p: int32*) { owns p[0..2]; }

extern void acquire(int32* p) { produces *p; }

void relay(int32* p) { produces *p; } by { step(); step(); close(); }

void duplicate(int32* p) {
    owns pair(p);
    produces *p;
} by {
    step();
    step();
    close();
}
```

```expect
fail: unproved obligation: `separate(memory((p as (int32 *))[0..1]), pair(p))`
```
