# An unwritten int placed by a known unsigned index is not returned

As with a signed index, and with the equality stated from the other side.

```c filename=t.c
void f(int *q, int *r, unsigned long i) {
}
```

```click
verifying "t.c";
void f(int32* q, int32* r, uint64 i) {
    consumes q[0..1];
    consumes uninitialized(r[0..1]);
    requires i == 1;
    requires q + i == r;
    produces q[0..2];
}
```

```expect
fail: has not initialized every byte of it
```
