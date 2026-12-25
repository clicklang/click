# A narrow index whose byte distance wraps is outside a wide range

The range has 64-bit bounds and the index is an `int32`. `-536870912 * 8` is zero
in a 32-bit word, but the element is 4 GiB before `p`.

```c filename=t.c
void f(long *p, int i) {
    p[i] = 2;
}
```

```click
verifying "t.c";
void f(int64 *p, int32 i) {
    owns p[0..1u64];
    requires i == -536870912;
    ensures true;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
