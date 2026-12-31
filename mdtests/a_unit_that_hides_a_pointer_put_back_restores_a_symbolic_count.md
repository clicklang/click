# A unit that hides a pointer, put back, restores a symbolic count

Each `slot` hides its own block, so two of them never become one instance. A
count says nothing of which ones it counts: `k - 1` of them and the one put back
are `k` again.

```c filename=t.c
void take(int *p);
void put(int *p);
void f(int *p, int k) {
    take(p);
    put(p);
}
```

```click
verifying "t.c";
resource slot(p: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void take(int32* p) { consumes slot(p); }
extern void put(int32* p) { produces slot(p); }
void f(int32* p, int32 k) {
    requires 1 <= k;
    owns k of slot(p);
}
```

```expect
pass
```
