# Rewrite an observed difference in a pointer offset

The premise compares mathematical integers. Its equality holds modulo
2⁶⁴, and the offset reads the same version of the same cell.

```click
theorem shift(i: uint64*) {
    requires (i[0] - 1u64) == 0u64;
    ensures i + (i[0] - 1u64) == i by {
        rewrite((i[0] - 1u64), 0u64);
        close();
    }
}
```

```expect
pass
```
