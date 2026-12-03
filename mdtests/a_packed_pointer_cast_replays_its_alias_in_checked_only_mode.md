# A checked cast recovers a complete word through the admitted alias

The load names `seen` at the point after the store through `dst`. Checked
replay uses the alias and alignment premises to recover the original pointer.
```c filename=packed.c
void pack(unsigned long *dst, unsigned long *seen, unsigned long *target) {
    *dst = (unsigned long)target | 1;
}
```
```click checked-only
verifying "packed.c";
void pack(uint64 *dst, uint64 *seen, uint64 *target) {
    owns dst[0];
    requires dst == seen;
    requires aligned(target, 8);
    ensures 1 == 1;
} by {
    step();
    have ((load<uint64>(seen) & ~3) as (uint64 *)) == target by {
        close();
    }
    step();
    close();
    have 1 == 1 by {
        close();
    }
    close();
}
termination by {
    check_termination_local("pack");
    check_termination_component("pack", normal);
    check_termination_callbacks();
    close();
}
```
```expect
pass
```

