# A call that writes and produces memory keeps what it promises

`both` promises the value it leaves in `*p`, beside the memory it produces.

```c filename=writes_and_promises.c
void take(int *q);
void both(int *p, int *q);

int f(int *p, int *q) {
    take(q);
    both(p, q);
    return *p;
}
```

```click
verifying "writes_and_promises.c";

extern void take(int32* q) {
    consumes q[0..1];
}

extern void both(int32* p, int32* q) {
    owns *p;
    produces q[0..1];
    ensures *p == 5;
}

int32 f(int32* p, int32* q) {
    owns *p;
    owns q[0..1];
    requires separate(memory(q[0..1]), memory(p[0..1]));
    requires *p == 5;
    ensures result == 5;
}
```

```expect
pass
```
