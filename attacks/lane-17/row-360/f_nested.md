# f_nested

```c filename=t.c
void wipe(unsigned char *q) { }
int look(const unsigned char *q) { return q[0]; }
void fill(unsigned char *q) { q[0] = 1; q[1] = 1; q[2] = 1; q[3] = 1; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z, unsigned char *y) {
    wipe(p); int r = look(z); fill(p); return r;
}
```

```click
resource outer(p: uint8*) { owns buf(p); }
resource buf(p: uint8*) { owns p[0..4]; }
verifying "t.c";
void wipe(uint8* q) { consumes q[0..4]; produces uninitialized(q[0..4]); }
int32 look(const uint8* q) { views q[0..4]; ensures result == q[0]; }
void fill(uint8* q) { consumes uninitialized(q[0..4]); produces q[0..4]; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, uint8* y) { views pp[0..1]; requires qq == pp; requires pp[0] == p; requires z == qq[0]; owns outer(p); ensures result == result; } by { with(outer(p)) { with(buf(p)) { step(); step(); step(); step(); } } step_until(function.exit); close(); }
```

```expect
fail: has not initialized every byte
```
