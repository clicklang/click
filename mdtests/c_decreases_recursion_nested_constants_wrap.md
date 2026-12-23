# a measure's constants wrap through nested sums and products

The argument grows by `2` on every call, so `f` never returns. The measure
nests sums inside constant products that pass 2^32, and reading them with
anything but arithmetic modulo 2^32 would make it seem to decrease.

```c filename=c_decreases_recursion_nested_constants_wrap.c
int f(unsigned x) {
    return f(x + 2u);
}
```

```click
verifying "c_decreases_recursion_nested_constants_wrap.c";

int32 f(uint32 x) {
    decreases ((2147483649u32 * (2147483647u32 * (2147483647u32 * x + 1u32) + 1u32)) as uint32);
    ensures 0 == 1;
}
```

```expect
fail: decreases at the recursive call
```
