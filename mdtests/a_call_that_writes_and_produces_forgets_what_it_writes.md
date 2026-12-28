# A call that writes and produces memory forgets what it writes

`both` may write `*p` and also hands back `q[0..1]`. Forgetting the produced
memory must not lose the write: `*p` keeps no earlier value.

```c filename=writes_then_produces.c
void take(int *q);
void both(int *p, int *q);

int f(int *p, int *q) {
    take(q);
    both(p, q);
    return *p;
}
```

```click
verifying "writes_then_produces.c";

extern void take(int32* q) {
    consumes q[0..1];
}

extern void both(int32* p, int32* q) {
    owns *p;
    produces q[0..1];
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
fail: result == 5
```
