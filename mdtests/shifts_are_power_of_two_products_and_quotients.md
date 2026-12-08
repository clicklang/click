# Shifts are power-of-two products and quotients

`click::integer` states C's unsigned shifts directly: `x << k` is
`x * 2^k` reduced modulo the word size (`uint32_shift_left_bits`,
`uint64_shift_left_bits`), and `x >> k` is the quotient `x / 2^k`
(`uint32_shift_right_bits`, `uint64_shift_right_bits`). When the product
fits, `uint32_shift_left_exact` drops the modulus. `uint32_or_widen` relates a
`uint32` `|` to the `uint64` one, so `uint32_or_low_bits` follows from
`uint64_or_low_bits`; `uint32_and_widen` does the same for `&`, so
`uint32_and_low_mask` reads a `uint32` low-bit mask as a remainder.

`join` is the surrogate-pair join of a UTF-16 decoder: the masked high half
moves above the low half's ten bits, and `low_ten` is the mask that keeps
those ten bits. `next_six` is the step of a UTF-8
encoder that drops the six bits it has written. The C count is an `int`; the
laws take an `int32` count at both widths.

```c filename=shifts.c
unsigned int join(unsigned int first_code, unsigned int second_code)
{
	return ((first_code & 0x3FF) << 10) | (second_code & 0x3FF);
}

unsigned int low_ten(unsigned int code)
{
	return code & 0x3FF;
}

unsigned long next_six(unsigned long codepoint)
{
	codepoint >>= 6;
	return codepoint;
}
```

```click
verifying "shifts.c";
import click::integer;

uint32 join(uint32 first_code, uint32 second_code) {
    ensures to_integer(result) == 1024 * to_integer(first_code & 1023u32) + to_integer(second_code & 1023u32);
} by {
    step_until(function.exit);
    have to_integer(first_code & 1023u32) <= 1023 by { close(); }
    have to_integer(second_code & 1023u32) <= 1023 by { close(); }
    have integer::power_of_two(8) == 256 by { close(); }
    have integer::power_of_two(10) == 1024 by {
        reveal(integer::power_of_two(10));
        reveal(integer::power_of_two(9));
        close();
    }
    have to_integer(first_code & 1023u32) * integer::power_of_two(10) < 4294967296 by {
        rewrite(integer::power_of_two(10), 1024);
        close();
    }
    apply(integer::uint32_shift_left_exact(first_code & 1023u32, 10));
    apply(integer::uint32_or_low_bits((first_code & 1023u32) << 10, second_code & 1023u32, 10, to_integer(first_code & 1023u32)));
    close();
}

uint32 low_ten(uint32 code) {
    ensures to_integer(result) == truncating_remainder(to_integer(code), 1024);
} by {
    step_until(function.exit);
    have integer::power_of_two(8) == 256 by { close(); }
    have integer::power_of_two(10) == 1024 by {
        reveal(integer::power_of_two(10));
        reveal(integer::power_of_two(9));
        close();
    }
    apply(integer::uint32_and_low_mask(code, 1023u32, 10));
    close();
}

uint64 next_six(uint64 codepoint) {
    ensures to_integer(result) == truncating_quotient(to_integer(old(codepoint)), 64);
} by {
    step_until(function.exit);
    have integer::power_of_two(6) == 64 by { close(); }
    apply(integer::uint64_shift_right_bits(old(codepoint), 6));
    close();
}
```

```expect
pass
```
