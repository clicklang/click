# A produced range no input covers cancels the footprint bound

`take` keeps `q[0..1]`, and `both` hands it back having been lent only `*p`.
Its footprint is not bounded by `*p`, so nothing separates it from `*p`.

```c filename=unaccounted_output.c
void take(int *q);
void both(int *p, int *q);

int f(int *p, int *q) {
    take(q);
    both(p, q);
    return *p;
}
```

```click
verifying "unaccounted_output.c";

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
} by {
    step();
    step();
    have separate(statement(1).footprint, memory(*p)) by {
        deduce(separate(memory(q[0..1]), memory(*p)));
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: separate(region(1).footprint, memory(p[0]))
```
