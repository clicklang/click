# A masked word read retains its written alias

The store carries a tagged pointer. A numeric read through the alias names
its own version; the read-over-write equation, reached through an explicit
address rewrite, gives it the stored bits. The same read still names `seen`
when a proof rewrites its address explicitly.

```c filename=packed.c
void pack(unsigned long *dst, unsigned long *seen, unsigned long *target) {
    *dst = (unsigned long)target | 1;
}
```

```click
verifying "packed.c";
void pack(uint64 *dst, uint64 *seen, uint64 *target) {
    owns dst[0];
    requires dst == seen;
    requires aligned(target, 8);
    ensures 1 == 1;
} by {
    step();
    have load<uint64>(dst) == (address(target) | 1) by close();
    have load<uint64>(seen) == (address(target) | 1) by {
        rewrite(seen, dst);
        close();
    }
    have (load<uint64>(seen) & 1) == 1 by {
        rewrite(load<uint64>(seen), address(target) | 1);
        close();
    }
    have load<uint64>(seen) == load<uint64>(dst) by {
        rewrite(seen, dst);
        close();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
