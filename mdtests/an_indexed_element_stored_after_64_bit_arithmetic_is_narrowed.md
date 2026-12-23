# An indexed element stored after 64-bit arithmetic is narrowed

A 16-bit cell keeps the low 16 bits of a 64-bit sum. The claim that it keeps the
whole sum is false, for example at `p[i] == 65535` and `k == 2`.

```c filename=indexed_narrowing.c
void add(unsigned short *p, unsigned long k, int i) {
    p[3] = (unsigned long)p[i] + k;
}
```

```click
verifying "indexed_narrowing.c";

void add(uint16* p, uint64 k, int32 i) {
    owns p[0..4];
    requires 0 <= i and i < 3;
    ensures to_integer(p[3]) == to_integer((old(p[i]) as uint64) + k);
}
```

```expect
fail: unclosed goal: to_integer(p[3]) == 
```
