# Memory given back unwritten through another name is not read

`take` gives back a byte unwritten. It was named through `b`, and the array it
rejoins is held through `a` with every byte written. That claim is from before
the call, so `rd` may not view the byte.

```c filename=t.c
void take(unsigned char *z, int k);
void rd(const unsigned char *z, int k);
void f(unsigned char *a, unsigned char *b)
{
	take(b + 3, 1);
	rd(a + 2, 3);
}
```

```click
verifying "t.c";
extern void take(uint8* z, int32 k) {
    requires 0 <= k;
    consumes z[0..k];
    produces uninitialized(z[0..k]);
}
extern void rd(const uint8* z, int32 k) {
    requires 0 <= k;
    views z[0..k];
}
void f(uint8* a, uint8* b) {
    requires b == a;
    consumes a[0..8];
}
```

```expect
fail: the caller has not initialized every byte of it
```
