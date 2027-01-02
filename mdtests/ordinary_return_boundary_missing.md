# An ordinary call cannot return a cell still inside a folded owner

```c filename=duplicate.c
void acquire(int *p);
void duplicate(int *p) { acquire(p); }
```

```click
verifying "duplicate.c";
resource pair(p: int32*) { owns p[0..2]; }

extern void acquire(int32* p) { produces *p; }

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
