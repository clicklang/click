# Memory handed back unwritten is not returned under another name

`f` holds one array at its entry. A call takes it, a later one hands it back
unwritten, and `e` is only another name for it.

```c filename=memory_handed_back_unwri.c
unsigned char gg[4];

void un(unsigned char *q);

void take(unsigned char *q);

unsigned char *give(unsigned char *w);

int f(unsigned char *e, int i) {
    un(gg);
    take(gg);
    unsigned char *r = give(gg);
    return 0;
}
```

```click
verifying "memory_handed_back_unwri.c";

extern void un(uint8* q) {
    consumes q[0..4];
    produces uninitialized(q[0..4]);
}

extern void take(uint8* q) {
    consumes uninitialized(q[0..4]);
}

extern uint8* give(uint8* w) {
    produces uninitialized(result[0..4]);
    ensures result == w;
}

int32 f(uint8* e, int32 i) {
    requires e + i == gg + i;
    requires 0 <= i;
    requires i <= 1;
    consumes gg[0..4];
    produces e[0..4];
    ensures 0 == 0;
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
