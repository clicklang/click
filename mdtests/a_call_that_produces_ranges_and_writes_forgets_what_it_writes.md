# A call that produces several ranges and writes forgets what it writes

The write to `*p` is stated after two produced ranges. `*p` keeps no earlier
value in this order either.

```c filename=produces_then_writes.c
void take(int *q);
void both(int *p, int *q);

int f(int *p, int *q) {
    take(q);
    both(p, q);
    return *p;
}
```

```click
verifying "produces_then_writes.c";

extern void take(int32* q) {
    consumes q[0..2];
}

extern void both(int32* p, int32* q) {
    produces q[0..1];
    produces q[1..2];
    owns *p;
}

int32 f(int32* p, int32* q) {
    owns *p;
    owns q[0..2];
    requires separate(memory(q[0..2]), memory(p[0..1]));
    requires *p == 5;
    ensures result == 5;
}
```

```expect
fail: result == 5
```
