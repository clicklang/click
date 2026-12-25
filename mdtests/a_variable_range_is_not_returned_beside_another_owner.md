# A variable range is not returned beside another owner

`z` is `p` through two stored names. The clause that supplies `z[0..n]` is the
unwritten one.

```c filename=t.c
void f(unsigned char *p, unsigned char *z, unsigned char **o, unsigned char **oo, unsigned long n) {
}
```

```click
verifying "t.c";
void f(uint8* p, uint8* z, uint8** o, uint8** oo, uint64 n) {
    owns o[0..1];
    requires oo == o;
    requires o[0] == p;
    requires z == oo[0];
    requires n == 1;
    consumes uninitialized(p[0..n]);
    produces z[0..n];
}
```

```expect
fail: has not initialized every byte of it
```
