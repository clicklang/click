# a refused measure shows its unsigned constant as written

`x` grows until it wraps to `0`, so `4294967295u32 - x` does not decrease on
every call. The refusal quotes the measure with its constant.

```c filename=a_refused_measure_spells_its_unsigned_constant.c
int f(unsigned x) {
    return f(x + 1u);
}
```

```click
verifying "a_refused_measure_spells_its_unsigned_constant.c";

int32 f(uint32 x) {
    decreases 4294967295u32 - x;
    ensures 0 == 1;
}
```

```expect
fail: `to_integer(4294967295u32) - to_integer(x)` decreases at the recursive call
```
