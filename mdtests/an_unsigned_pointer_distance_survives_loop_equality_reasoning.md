# An unsigned pointer distance survives loop equality reasoning

The scan relates its cursor to the original buffer using a cast of a pointer
difference. Reconstructing this offset must preserve the unsigned index.

```c filename=loop.c
int scan(unsigned char *base, unsigned long n) {
    unsigned char *p = base;
    while ((unsigned long)(p - base) < n && *p != 34) {
        p++;
    }
    return 0;
}
```

```click
import click::integer;
import click::separation;
verifying "loop.c";
int32 scan(uint8* base, uint64 n) {
    views base[0u64..n];
    requires same_allocation(base, base);
    requires base != 0;
    requires 0u64 < n and n < 2147483647u64;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(p - base);
        invariant same_allocation(p, base);
        invariant 0 <= to_integer(p - base) and to_integer(p - base) <= to_integer(n);
        invariant p == base + ((p - base) as uint64);
        maintain by {
            have ((p - base) as uint64) < n by { close(); }
            step();
            have p == at(loop(0).head, p) + 1u64 by { close(); }
            have to_integer(((at(loop(0).head, p) - base) as uint64)) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer(((at(loop(0).head, p) - base) as uint64), 1u64));
            apply(integer::uint8_pointer_add_associate_uint64(base, ((at(loop(0).head, p) - base) as uint64), 1u64));
            have p == base + (((at(loop(0).head, p) - base) as uint64) + 1u64) by { close(); }
            have same_allocation(base, p) by { close(); }
            have ((at(loop(0).head, p) - base) as uint64) + 1u64 <= n by { close(); }
            have viewable(memory(base[0u64..n])) by { observe(base[0u64..n]); }
            apply(separation::viewable_offset_nonnull(base, 0u64, n, ((at(loop(0).head, p) - base) as uint64) + 1u64));
            have p != 0 by { close(); }
            apply(integer::uint8_pointer_distance_of_offset_uint64(base, p, ((at(loop(0).head, p) - base) as uint64) + 1u64));
            have (p - base) as uint64 == ((at(loop(0).head, p) - base) as uint64) + 1u64 by { close(); }
            have p == base + ((p - base) as uint64) by {
                rewrite((p - base) as uint64, ((at(loop(0).head, p) - base) as uint64) + 1u64);
                close();
            }
        }
    }
    step_until(function.exit);
}
```

```expect
pass
```
