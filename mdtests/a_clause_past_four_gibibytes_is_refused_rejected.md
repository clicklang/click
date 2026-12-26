# A memory clause past 4 GiB is refused, not a crash

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(struct b *p) { return 0; }
```

```click
verifying "run.c";

int32 f(struct b* p) {
    owns p[0..2];
    ensures result == 0;
}
```

```expect
fail: segment overflows byte count
```
