# A call that produces several ranges and writes forgets what it writes

The write to `*p` is stated after two produced ranges. `*p` keeps no earlier
value in this order either.

```c filename=produces_then_writes.c
void take(int *q, int *r);
void all(int *p, int *q, int *r);

int f(int *p, int *q, int *r) {
    take(q, r);
    all(p, q, r);
    return *p;
}
```

```click
verifying "produces_then_writes.c";

extern void take(int32* q, int32* r) {
    consumes *q;
    consumes *r;
}

extern void all(int32* p, int32* q, int32* r) {
    produces *q;
    produces *r;
    owns *p;
}

int32 f(int32* p, int32* q, int32* r) {
    owns *p;
    owns *q;
    owns *r;
    requires separate(memory(*q), memory(*r));
    requires separate(memory(*p), memory(*q));
    requires separate(memory(*p), memory(*r));
    requires separate(memory(*p), (memory(*q) * memory(*r)));
    requires *p == 5;
    ensures result == 5;
}
```

```expect
fail: result == 5
```
