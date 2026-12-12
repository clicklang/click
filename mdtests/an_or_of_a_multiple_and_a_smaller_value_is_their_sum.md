# An `|` of a multiple and a smaller value is their sum

`click::integer` defines `|` bit by bit (`uint64_or_bits`) and derives from it
that `x | y` is `x + y` when `x` is a multiple of `2^k` and `y < 2^k`
(`uint64_or_low_bits`). This is the shape of joining the two halves of a
UTF-16 surrogate pair, whose high half is shifted above the low half's ten
bits. `close` evaluates `power_of_two(8)`; the proof unfolds `power_of_two(10)`
down to it.

```c filename=join_bits.c
unsigned long join_bits(unsigned long high, unsigned long low) { return high | low; }
```

```click
verifying "join_bits.c";
import click::integer;

theorem join_is_sum(high: uint64, low: uint64) {
    requires high % 1024u64 == 0u64;
    requires low < 1024u64;
    ensures to_integer(high | low) == to_integer(high) + to_integer(low) by {
        have integer::power_of_two(8) == 256 by { close(); }
        have integer::power_of_two(10) == 1024 by {
            reveal(integer::power_of_two(10));
            reveal(integer::power_of_two(9));
            close();
        }
        apply(integer::uint64_remainder_to_integer(high, 1024u64));
        apply(integer::uint64_divide_to_integer(high, 1024u64));
        apply(integer::truncation_identity(to_integer(high), 1024));
        have to_integer(high % 1024u64) == 0 by { close(); }
        have to_integer(high) == to_integer(high / 1024u64) * 1024 by { close(); }
        have integer::power_of_two(10) * to_integer(high / 1024u64) == 1024 * to_integer(high / 1024u64) by {
            rewrite(integer::power_of_two(10), 1024);
        }
        have to_integer(high) == integer::power_of_two(10) * to_integer(high / 1024u64) by { close(); }
        apply(integer::uint64_or_low_bits(high, low, 10, to_integer(high / 1024u64)));
    }
}

uint64 join_bits(uint64 high, uint64 low) {
    requires high % 1024u64 == 0u64;
    requires low < 1024u64;
    ensures to_integer(result) == to_integer(high) + to_integer(low);
} by {
    apply(join_is_sum(high, low));
}
```

```expect
pass
```
