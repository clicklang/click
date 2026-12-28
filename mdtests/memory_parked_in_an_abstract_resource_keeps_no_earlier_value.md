# Memory parked in an abstract resource keeps no earlier value

`unpark` hands `p[0]` back holding 7, where `top` had stored 1. The two values
must not both hold.

```c filename=parked_memory.c
void park(int *p);
void unpark(int *p);

int top(int *p) {
    p[0] = 1;
    park(p);
    unpark(p);
    return p[0];
}
```

```click
verifying "parked_memory.c";

abstract resource parked(p: int32*);

extern void park(int32* p) {
    consumes p[0..1];
    produces parked(p);
    ensures p[0] == old(p[0]);
}

extern void unpark(int32* p) {
    consumes parked(p);
    produces p[0..1];
    ensures p[0] == 7;
}

int32 top(int32* p) {
    owns p[0..1];
    ensures 1 == 2;
}
```

```expect
fail: 1 == 2
```
