# A low-bit mask keeps a value below its width and reduces any value

`click::integer` defines `&` bit by bit (`uint64_and_bits`) and derives the
low-mask laws from it: `x & (2^k - 1)` is `x mod 2^k`
(`uint64_and_low_mask`), and it is `x` when `x < 2^k`
(`uint64_and_low_mask_keep`). `power_of_two(k)` evaluates at a constant `k`.

```c filename=low_bits.c
unsigned long low_bits(unsigned long code) { return code & 127; }
```

```click
verifying "low_bits.c";
import click::integer;

theorem low_seven_bits(x: uint64) {
    ensures to_integer(x & 127u64) == truncating_remainder(to_integer(x), 128) by {
        have integer::power_of_two(7) == 128 by { close(); }
        apply(integer::uint64_and_low_mask(x, 127u64, 7));
    }
}

theorem low_seven_bits_keep(x: uint64) {
    requires x < 128u64;
    ensures (x & 127u64) == x by {
        have integer::power_of_two(7) == 128 by { close(); }
        apply(integer::uint64_and_low_mask_keep(x, 127u64, 7));
    }
}

uint64 low_bits(uint64 code) {
    requires code < 128u64;
    ensures result == code;
} by {
    apply(low_seven_bits_keep(code));
}
```

```expect
pass
```
