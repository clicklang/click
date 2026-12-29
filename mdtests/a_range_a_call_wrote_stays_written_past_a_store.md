# A range a call wrote stays written past a store

`fill` writes all that the clause left unwritten, so nothing that `f` does later
makes it unwritten.

```c filename=t.c
void fill(unsigned char *q, unsigned long n);

int f(unsigned char *p, unsigned long n) {
    int i = 0;
    fill(p, n);
    p[0] = 7;
    i = 1;
    return i;
}
```

```click
verifying "t.c";
extern void fill(uint8* q, uint64 n) {
    consumes uninitialized(q[0..n]);
    produces q[0..n];
}

int32 f(uint8* p, uint64 n) {
    requires 1 <= n and n < 100;
    consumes uninitialized(p[0..n]);
    produces p[0..n];
    ensures result == 1;
}
```

```expect
pass
```
