# A byte written again returns a range of any length

`clear` hands back `p[0]` unwritten. The store writes it again, so all of
`p[0..n]` is written when `f` returns.

```c filename=t.c
void clear(unsigned char *q) { *q = 1; }
void f(unsigned char *p, unsigned int n) {
    clear(p);
    p[0] = 1;
}
```

```click
verifying "t.c";
void clear(uint8* q) {
    consumes *q;
    produces uninitialized(*q);
}
void f(uint8* p, uint32 n) {
    requires 1 <= n and n <= 100;
    owns p[0..n];
}
```

```expect
pass
```
