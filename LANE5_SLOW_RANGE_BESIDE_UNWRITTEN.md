# Master hangs on a call that takes 2^20 ints beside an unwritten buffer

On master 7cd2653e01 `click verify` on the program below does not finish in 20
seconds. With 16 and 1,024 elements in place of 1048576 the calls cost 2,393 and
3,184 work units. Without the unwritten buffer the size does not matter.
Parameter memory is recorded as written one element at a time there.

```c filename=t.c
void fill(int *q, unsigned long m);
void touch(int *q, unsigned long m);
int f(int *p, int *u, unsigned long m) { fill(u, m); int r = p[5]; touch(p, 1048576); return 1; }
```

```click
verifying "t.c";
extern void fill(int32* q, uint64 m) { consumes uninitialized(q[0..m]); produces q[0..m]; }
extern void touch(int32* q, uint64 m) { owns q[0..m]; }
int32 f(int32* p, int32* u, uint64 m) { owns p[0..1048576]; consumes uninitialized(u[0..m]); produces u[0..m]; ensures result == 1; }
```

```expect
pass
```
