# A range of any length after an unwritten byte is returned

`p[1..n]` starts past the unwritten byte, which is returned as unwritten.

```c filename=t.c
void clear(unsigned char *q) { *q = 1; }
void f(unsigned char *p, unsigned int n) {
    clear(p);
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
    consumes p[0..1];
    produces uninitialized(p[0..1]);
    owns p[1..n];
}
```

```expect
pass
```
