# An exact rewrite matches a stored word under an integer mask

```c filename=packed.c
void pack(unsigned long *dst, unsigned long *target) {
    *dst = (unsigned long)target | (*dst & 1);
}
```

```click
verifying "packed.c";
void pack(uint64 *dst, uint64 *target) {
    owns dst[0];
    requires aligned(target, 8);
    requires (load<uint64>(dst) & 1u64) == 0u64;
    ensures 1 == 1;
} by {
    step();
    have load<uint64>(dst) == address(target) by close();
    have (load<uint64>(dst) & ~3u64) == address(target) by {
        rewrite(load<uint64>(dst), address(target));
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
