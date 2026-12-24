# A reversed range whose byte count wraps holds nothing

`-536870911 * 8` is 8 in a 32-bit word. The range still ends before it starts,
so it holds no element for the write.

```c filename=t.c
void f(long *p, int n) {
    p[0] = 2;
}
```

```click
verifying "t.c";
void f(int64 *p, int32 n) {
    owns p[0..n];
    requires n == -536870911;
    ensures true;
}
```

```expect
fail: missing resource fact `owns p[0]`
```
