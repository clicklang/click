# A pointer is not stepped after a call that may return another block

`grow` does not say whether it returns the block it was given, so it may have
freed it.

```c filename=t.c
int *grow(int *p);
void drop(int *p);
int f(int *a) { int *b = grow(a); int *q = a + 1; drop(b); return 0; }
```

```click
verifying "t.c";
extern int32* grow(int32* p) { consumes p[0..2]; consumes allocation(p, 8); requires p != 0; produces result[0..2]; produces allocation(result, 8); ensures result != 0; }
extern void drop(int32* p) { consumes p[0..2]; consumes allocation(p, 8); }
int32 f(int32* a) { consumes a[0..2]; consumes allocation(a, 8); requires a != 0; ensures 0 == 0; } by { step_until(function.exit); close(); }
```

```expect
fail: use of a pointer into a freed allocation
```
