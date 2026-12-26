verifying "cJSON.c";
import "cjson-parse-hex4.click";
import click::integer;
import click::separation;

function escape_code(a: uint8, b: uint8, c: uint8, d: uint8) -> Integer {
    if is_hex(a) and is_hex(b) and is_hex(c) and is_hex(d) {
        4096 * hex_value(a) + 256 * hex_value(b) + 16 * hex_value(c) + hex_value(d)
    } else { 0 }
}

theorem escape_code_of_hex(a: uint8, b: uint8, c: uint8, d: uint8) {
    requires is_hex(a) and is_hex(b) and is_hex(c) and is_hex(d);
    ensures escape_code(a, b, c, d) == 4096 * hex_value(a) + 256 * hex_value(b) + 16 * hex_value(c) + hex_value(d) by {
        reveal(escape_code(a, b, c, d));
        have (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 by { close(); }
        have (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 by { close(); }
        have (if (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(d) { 1 } else { 0 } } else { 0 }) == 1 by { close(); }
        close();
    }
}

theorem escape_code_of_not_hex(a: uint8, b: uint8, c: uint8, d: uint8) {
    requires not (is_hex(a) and is_hex(b) and is_hex(c) and is_hex(d));
    ensures escape_code(a, b, c, d) == 0 by {
        reveal(escape_code(a, b, c, d));
        if is_hex(a) and is_hex(b) {
            have (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 by { close(); }
            if is_hex(c) {
                have (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 by { close(); }
                have (if (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(d) { 1 } else { 0 } } else { 0 }) == 0 by { close(); }
                close();
            } else {
                have (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 0 by { close(); }
                have (if (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(d) { 1 } else { 0 } } else { 0 }) == 0 by { close(); }
                close();
            }
        } else {
            have (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 0 by {
                if is_hex(a) {
                    have not is_hex(b) by { close(); }
                    close();
                } else {
                    close();
                }
            }
            have (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 0 by { close(); }
            have (if (if (if is_hex(a) { if is_hex(b) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(c) { 1 } else { 0 } } else { 0 }) == 1 { if is_hex(d) { 1 } else { 0 } } else { 0 }) == 0 by { close(); }
            close();
        }
    }
}

theorem escape_code_range(a: uint8, b: uint8, c: uint8, d: uint8) {
    ensures 0 <= escape_code(a, b, c, d) and escape_code(a, b, c, d) <= 65535 by {
        if is_hex(a) and is_hex(b) and is_hex(c) and is_hex(d) {
            apply(escape_code_of_hex(a, b, c, d));
            apply(hex_value_range(a));
            apply(hex_value_range(b));
            apply(hex_value_range(c));
            apply(hex_value_range(d));
            close();
        } else {
            apply(escape_code_of_not_hex(a, b, c, d));
            close();
        }
    }
}

theorem or_and_step(x: uint64, a: uint64, m: uint64) {
    requires a % 2u64 == 0u64;
    requires m % 2u64 == 1u64;
    ensures to_integer((x | a) & m) == 2 * to_integer(((x / 2u64) | (a / 2u64)) & (m / 2u64)) + to_integer(x % 2u64) by {
        apply(integer::uint64_or_bits(x, a));
        have to_integer(x % 2u64) <= 1 by { close(); }
        have to_integer(x | a) == to_integer((x / 2u64) | (a / 2u64)) * 2 + to_integer(x % 2u64) by { close(); }
        apply(integer::uint64_divide_to_integer(x | a, 2u64));
        apply(integer::uint64_remainder_to_integer(x | a, 2u64));
        apply(integer::nonnegative_quotient_from_remainder(to_integer(x | a), 2, to_integer((x / 2u64) | (a / 2u64)), to_integer(x % 2u64)));
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(x | a), 2, to_integer((x / 2u64) | (a / 2u64)), to_integer(x % 2u64)));
        have ((x | a) / 2u64) == ((x / 2u64) | (a / 2u64)) by { close(); }
        have to_integer((x | a) % 2u64) == to_integer(x % 2u64) by { close(); }
        apply(integer::uint64_and_bits(x | a, m));
        have to_integer((x | a) & m) == 2 * to_integer(((x | a) / 2u64) & (m / 2u64)) + to_integer(x % 2u64) by { close(); }
        rewrite((x / 2u64) | (a / 2u64), (x | a) / 2u64);
    }
}

theorem or_one_low_bit(z: uint64) {
    ensures to_integer((z | 1u64) % 2u64) == 1 by {
        apply(integer::uint64_or_bits(z, 1u64));
        have to_integer(z % 2u64) <= 1 by { close(); }
        have to_integer(z | 1u64) == to_integer((z / 2u64) | 0u64) * 2 + 1 by { close(); }
        apply(integer::uint64_remainder_to_integer(z | 1u64, 2u64));
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(z | 1u64), 2, to_integer((z / 2u64) | 0u64), 1));
    }
}

theorem or_and_two(y: uint64) {
    ensures to_integer((y | 2u64) & 2u64) == 2 by {
        apply(integer::uint64_or_bits(y, 2u64));
        have to_integer(y % 2u64) <= 1 by { close(); }
        have to_integer(y | 2u64) == to_integer((y / 2u64) | 1u64) * 2 + to_integer(y % 2u64) by { close(); }
        apply(integer::uint64_divide_to_integer(y | 2u64, 2u64));
        apply(integer::nonnegative_quotient_from_remainder(to_integer(y | 2u64), 2, to_integer((y / 2u64) | 1u64), to_integer(y % 2u64)));
        have ((y | 2u64) / 2u64) == ((y / 2u64) | 1u64) by { close(); }
        apply(integer::uint64_and_bits(y | 2u64, 2u64));
        have to_integer((y | 2u64) & 2u64) == 2 * to_integer(((y | 2u64) / 2u64) & 1u64) by { close(); }
        apply(integer::uint64_and_bits((y / 2u64) | 1u64, 1u64));
        apply(or_one_low_bit(y / 2u64));
        have to_integer(((y / 2u64) | 1u64) & 1u64) == 1 by { close(); }
        close();
    }
}

theorem halves(x: uint64) {
    ensures to_integer(x) == 2 * to_integer(x / 2u64) + to_integer(x % 2u64) and 0 <= to_integer(x % 2u64) and to_integer(x % 2u64) <= 1 by {
        apply(integer::uint64_divide_to_integer(x, 2u64));
        apply(integer::uint64_remainder_to_integer(x, 2u64));
        apply(integer::truncation_identity(to_integer(x), 2));
        have to_integer(x % 2u64) <= 1 by { close(); }
        close();
    }
}

theorem continuation_byte(c: uint64) {
    ensures to_integer((c | 128u64) & 191u64) == 128 + truncating_remainder(to_integer(c), 64) by {
        apply(or_and_step(c, 128u64, 191u64));
        apply(or_and_step(c / 2u64, 64u64, 95u64));
        apply(or_and_step(c / 2u64 / 2u64, 32u64, 47u64));
        apply(or_and_step(c / 2u64 / 2u64 / 2u64, 16u64, 23u64));
        apply(or_and_step(c / 2u64 / 2u64 / 2u64 / 2u64, 8u64, 11u64));
        apply(or_and_step(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64, 4u64, 5u64));
        apply(or_and_two(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 / 2u64));
        apply(halves(c));
        apply(halves(c / 2u64));
        apply(halves(c / 2u64 / 2u64));
        apply(halves(c / 2u64 / 2u64 / 2u64));
        apply(halves(c / 2u64 / 2u64 / 2u64 / 2u64));
        apply(halves(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64));
        have to_integer((c | 128u64) & 191u64) == 128 + to_integer(c % 2u64) + 2 * to_integer(c / 2u64 % 2u64) + 4 * to_integer(c / 2u64 / 2u64 % 2u64) + 8 * to_integer(c / 2u64 / 2u64 / 2u64 % 2u64) + 16 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 % 2u64) + 32 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 % 2u64) by { close(); }
        have to_integer(c) == 64 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 / 2u64) + (to_integer(c % 2u64) + 2 * to_integer(c / 2u64 % 2u64) + 4 * to_integer(c / 2u64 / 2u64 % 2u64) + 8 * to_integer(c / 2u64 / 2u64 / 2u64 % 2u64) + 16 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 % 2u64) + 32 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 % 2u64)) by { close(); }
        apply(integer::nonnegative_remainder_from_reconstruction(to_integer(c), 64, to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 / 2u64), to_integer(c % 2u64) + 2 * to_integer(c / 2u64 % 2u64) + 4 * to_integer(c / 2u64 / 2u64 % 2u64) + 8 * to_integer(c / 2u64 / 2u64 / 2u64 % 2u64) + 16 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 % 2u64) + 32 * to_integer(c / 2u64 / 2u64 / 2u64 / 2u64 / 2u64 % 2u64)));
        close();
    }
}

theorem quotient_64_then_64(n: Integer) {
    requires 0 <= n;
    ensures truncating_quotient(truncating_quotient(n, 64), 64) == truncating_quotient(n, 4096) by {
        apply(integer::truncation_identity(n, 64));
        apply(integer::nonnegative_dividend_remainder(n, 64));
        apply(integer::positive_divisor_remainder_upper(n, 64));
        have 0 <= truncating_quotient(n, 64) by { close(); }
        apply(integer::truncation_identity(truncating_quotient(n, 64), 64));
        apply(integer::nonnegative_dividend_remainder(truncating_quotient(n, 64), 64));
        apply(integer::positive_divisor_remainder_upper(truncating_quotient(n, 64), 64));
        have n == truncating_quotient(truncating_quotient(n, 64), 64) * 4096 + (64 * truncating_remainder(truncating_quotient(n, 64), 64) + truncating_remainder(n, 64)) by { close(); }
        apply(integer::nonnegative_quotient_from_remainder(n, 4096, truncating_quotient(truncating_quotient(n, 64), 64), 64 * truncating_remainder(truncating_quotient(n, 64), 64) + truncating_remainder(n, 64)));
    }
}

theorem quotient_4096_then_64(n: Integer) {
    requires 0 <= n;
    ensures truncating_quotient(truncating_quotient(n, 4096), 64) == truncating_quotient(n, 262144) by {
        apply(integer::truncation_identity(n, 4096));
        apply(integer::nonnegative_dividend_remainder(n, 4096));
        apply(integer::positive_divisor_remainder_upper(n, 4096));
        have 0 <= truncating_quotient(n, 4096) by { close(); }
        apply(integer::truncation_identity(truncating_quotient(n, 4096), 64));
        apply(integer::nonnegative_dividend_remainder(truncating_quotient(n, 4096), 64));
        apply(integer::positive_divisor_remainder_upper(truncating_quotient(n, 4096), 64));
        have n == truncating_quotient(truncating_quotient(n, 4096), 64) * 262144 + (4096 * truncating_remainder(truncating_quotient(n, 4096), 64) + truncating_remainder(n, 4096)) by { close(); }
        apply(integer::nonnegative_quotient_from_remainder(n, 262144, truncating_quotient(truncating_quotient(n, 4096), 64), 4096 * truncating_remainder(truncating_quotient(n, 4096), 64) + truncating_remainder(n, 4096)));
    }
}

function pair_code(v: Integer, w: Integer) -> Integer {
    65536 + 1024 * (v - 55296) + (w - 56320)
}

uint8 utf16_literal_to_utf8(const uint8 * const input_pointer, const uint8 * const input_end, uint8 ** output_pointer) {
    requires same_allocation(input_pointer, input_end);
    requires 6i64 <= input_end - input_pointer;
    views input_pointer[0u64..(input_end - input_pointer) as uint64];
    owns output_pointer[0..1];
    owns uninitialized(output_pointer[0][0..4]);
    let out: uint8* = old(output_pointer[0]);
    let n = to_integer(old(input_end - input_pointer));
    let v = escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]));
    let w = escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]));
    let c = pair_code(v, w);
    ensures 56320 <= v and v <= 57343 implies result == 0;
    ensures (v < 55296 or 57343 < v) implies result == 6;
    ensures v < 128 implies output_pointer[0] == out + 1u64 and defined((let written: uint8* = out; written[0])) and to_integer((let written: uint8* = out; written[0])) == v;
    ensures 128 <= v and v < 2048 implies output_pointer[0] == out + 2u64
        and defined((let written: uint8* = out; written[0])) and to_integer((let written: uint8* = out; written[0])) == 192 + truncating_quotient(v, 64) and defined((let written: uint8* = out; written[1])) and to_integer((let written: uint8* = out; written[1])) == 128 + truncating_remainder(v, 64);
    ensures 2048 <= v and (v < 55296 or 57343 < v) implies output_pointer[0] == out + 3u64
        and defined((let written: uint8* = out; written[0])) and to_integer((let written: uint8* = out; written[0])) == 224 + truncating_quotient(v, 4096) and defined((let written: uint8* = out; written[1])) and to_integer((let written: uint8* = out; written[1])) == 128 + truncating_remainder(truncating_quotient(v, 64), 64)
        and defined((let written: uint8* = out; written[2])) and to_integer((let written: uint8* = out; written[2])) == 128 + truncating_remainder(v, 64);
    ensures 55296 <= v and v <= 56319 and n < 12 implies result == 0;
    ensures 55296 <= v and v <= 56319 and 12 <= n and not (old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= w and w <= 57343) implies result == 0;
    ensures 55296 <= v and v <= 56319 and 12 <= n and old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= w and w <= 57343 implies result == 12
        and output_pointer[0] == out + 4u64
        and defined((let written: uint8* = out; written[0])) and to_integer((let written: uint8* = out; written[0])) == 240 + truncating_quotient(c, 262144)
        and defined((let written: uint8* = out; written[1])) and to_integer((let written: uint8* = out; written[1])) == 128 + truncating_remainder(truncating_quotient(c, 4096), 64)
        and defined((let written: uint8* = out; written[2])) and to_integer((let written: uint8* = out; written[2])) == 128 + truncating_remainder(truncating_quotient(c, 64), 64)
        and defined((let written: uint8* = out; written[3])) and to_integer((let written: uint8* = out; written[3])) == 128 + truncating_remainder(c, 64);
} by {
    have viewable(memory(input_pointer[0u64..(input_end - input_pointer) as uint64])) by { observe(input_pointer[0u64..(input_end - input_pointer) as uint64]); }
    have 6u64 <= ((input_end - input_pointer) as uint64) by { close(); }
    // Carry the four defined reads across each local declaration and initializer.
    instantiate(forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }, 2u64);
    have defined(input_pointer[2u64]) by { close(); }
    instantiate(forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }, 3u64);
    have defined(input_pointer[3u64]) by { close(); }
    instantiate(forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }, 4u64);
    have defined(input_pointer[4u64]) by { close(); }
    instantiate(forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }, 5u64);
    have defined(input_pointer[5u64]) by { close(); }
    step();
    have separate(statement(0).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(0).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(0).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(0).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(0).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(0).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(0).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(0).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(0).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(0).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(0).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(0).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(0).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(0).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(0).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(0).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(1).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(1).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(1).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(1).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(1).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(1).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(1).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(1).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(1).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(1).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(1).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(1).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(1).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(1).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(1).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(1).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(2).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(2).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(2).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(2).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(2).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(2).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(2).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(2).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(2).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(2).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(2).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(2).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(2).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(2).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(2).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(2).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(3).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(3).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(3).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(3).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(3).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(3).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(3).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(3).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(3).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(3).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(3).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(3).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(3).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(3).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(3).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(3).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(4).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(4).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(4).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(4).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(4).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(4).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(4).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(4).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(4).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(4).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(4).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(4).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(4).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(4).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(4).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(4).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(5).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(5).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(5).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(5).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(5).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(5).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(5).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(5).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(5).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(5).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(5).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(5).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(5).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(5).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(5).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(5).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(6).region(0).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(6).region(0).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(6).region(0).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(6).region(0).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(6).region(0).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(6).region(0).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(6).region(0).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(6).region(0).exit, defined(input_pointer[5u64])) by { close(); }
    step();
    have separate(statement(6).region(1).footprint, memory(input_pointer[2u64])) by { close(); }
    have at(statement(6).region(1).exit, defined(input_pointer[2u64])) by { close(); }
    have separate(statement(6).region(1).footprint, memory(input_pointer[3u64])) by { close(); }
    have at(statement(6).region(1).exit, defined(input_pointer[3u64])) by { close(); }
    have separate(statement(6).region(1).footprint, memory(input_pointer[4u64])) by { close(); }
    have at(statement(6).region(1).exit, defined(input_pointer[4u64])) by { close(); }
    have separate(statement(6).region(1).footprint, memory(input_pointer[5u64])) by { close(); }
    have at(statement(6).region(1).exit, defined(input_pointer[5u64])) by { close(); }
    step_until(statement(9).entry);
    have to_integer(program::first_code) == escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by {
        if is_hex(input_pointer[2]) and is_hex(input_pointer[3]) and is_hex(input_pointer[4]) and is_hex(input_pointer[5]) {
            apply(escape_code_of_hex(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
            close();
        } else {
            apply(escape_code_of_not_hex(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
            close();
        }
    }
    if program::first_code >= 55296u32 and program::first_code <= 56319u32 {
        have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 by { close(); }
        have (escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296 or 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5])) implies false by {
            intro() {
                if escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296 {
                    deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                } else {
                    have 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                    deduce(57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]), escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319);
                }
            }
        }
        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 128 implies false by {
            intro() { deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 128, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5])); }
        }
        have 128 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048 implies false by {
            intro() {
                have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048 by { close(); }
                deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
            }
        }
        step();
        step();
        step();
        step();
        step();
        apply(integer::uint8_pointer_distance_after_step(input_pointer, input_end, 6u64));
        have to_integer(input_end - program::second_sequence) == to_integer(input_end - input_pointer) - 6 by { close(); }
        if to_integer(input_end - input_pointer) < 12 {
            have to_integer(input_end - program::second_sequence) < 6 by { close(); }
            step_until(function.exit);
        } else {
            have to_integer(input_end - program::second_sequence) >= 6 by { close(); }
            if input_pointer[6] == 92u8 and input_pointer[7] == 117u8 {
                step_until(statement(10).statement(5).entry);
                // The length check now justifies bytes 8 through 11 at entry.
                // Preserve them through the first call and the local writes.
                have 12u64 <= ((input_end - input_pointer) as uint64) by { close(); }
                have 0u64 <= 8u64 and 8u64 < ((input_end - input_pointer) as uint64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }), 8u64);
                have at(function.entry, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(0).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(0).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(0).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(0).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(1).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(1).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(1).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(1).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(2).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(2).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(2).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(2).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(3).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(3).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(3).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(3).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(4).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(4).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(4).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(4).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(5).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(5).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(5).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(5).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(6).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(6).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(6).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(6).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(8).call(parse_hex4, 0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(8).call(parse_hex4, 0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(8).assignment(first_code, 0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(8).assignment(first_code, 0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(10).statement(0).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(10).statement(0).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(10).statement(0).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(10).statement(0).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(10).statement(1).region(0).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(10).statement(1).region(0).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(10).statement(1).region(1).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(10).statement(1).region(1).exit, defined(input_pointer[8u64])) by { close(); }
                have separate(statement(10).statement(2).footprint, memory(input_pointer[8u64])) by { close(); }
                have at(statement(10).statement(2).exit, defined(input_pointer[8u64])) by { close(); }
                have 0u64 <= 9u64 and 9u64 < ((input_end - input_pointer) as uint64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }), 9u64);
                have at(function.entry, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(0).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(0).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(0).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(0).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(1).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(1).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(1).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(1).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(2).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(2).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(2).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(2).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(3).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(3).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(3).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(3).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(4).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(4).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(4).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(4).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(5).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(5).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(5).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(5).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(6).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(6).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(6).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(6).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(8).call(parse_hex4, 0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(8).call(parse_hex4, 0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(8).assignment(first_code, 0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(8).assignment(first_code, 0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(10).statement(0).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(10).statement(0).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(10).statement(0).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(10).statement(0).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(10).statement(1).region(0).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(10).statement(1).region(0).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(10).statement(1).region(1).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(10).statement(1).region(1).exit, defined(input_pointer[9u64])) by { close(); }
                have separate(statement(10).statement(2).footprint, memory(input_pointer[9u64])) by { close(); }
                have at(statement(10).statement(2).exit, defined(input_pointer[9u64])) by { close(); }
                have 0u64 <= 10u64 and 10u64 < ((input_end - input_pointer) as uint64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }), 10u64);
                have at(function.entry, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(0).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(0).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(0).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(0).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(1).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(1).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(1).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(1).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(2).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(2).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(2).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(2).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(3).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(3).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(3).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(3).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(4).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(4).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(4).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(4).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(5).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(5).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(5).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(5).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(6).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(6).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(6).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(6).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(8).call(parse_hex4, 0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(8).call(parse_hex4, 0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(8).assignment(first_code, 0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(8).assignment(first_code, 0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(10).statement(0).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(10).statement(0).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(10).statement(0).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(10).statement(0).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(10).statement(1).region(0).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(10).statement(1).region(0).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(10).statement(1).region(1).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(10).statement(1).region(1).exit, defined(input_pointer[10u64])) by { close(); }
                have separate(statement(10).statement(2).footprint, memory(input_pointer[10u64])) by { close(); }
                have at(statement(10).statement(2).exit, defined(input_pointer[10u64])) by { close(); }
                have 0u64 <= 11u64 and 11u64 < ((input_end - input_pointer) as uint64) by { close(); }
                instantiate(at(function.entry, forall (k: uint64) { 0u64 <= k and k < ((input_end - input_pointer) as uint64) implies defined(input_pointer[k]) }), 11u64);
                have at(function.entry, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(0).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(0).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(0).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(0).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(1).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(1).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(1).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(1).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(2).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(2).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(2).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(2).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(3).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(3).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(3).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(3).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(4).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(4).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(4).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(4).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(5).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(5).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(5).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(5).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(6).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(6).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(6).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(6).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(8).call(parse_hex4, 0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(8).call(parse_hex4, 0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(8).assignment(first_code, 0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(8).assignment(first_code, 0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(10).statement(0).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(10).statement(0).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(10).statement(0).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(10).statement(0).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(10).statement(1).region(0).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(10).statement(1).region(0).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(10).statement(1).region(1).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(10).statement(1).region(1).exit, defined(input_pointer[11u64])) by { close(); }
                have separate(statement(10).statement(2).footprint, memory(input_pointer[11u64])) by { close(); }
                have at(statement(10).statement(2).exit, defined(input_pointer[11u64])) by { close(); }
                step_until(statement(10).statement(6).entry);
                have to_integer(program::second_code) == escape_code(input_pointer[8], input_pointer[9], input_pointer[10], input_pointer[11]) by {
                    if is_hex(input_pointer[8]) and is_hex(input_pointer[9]) and is_hex(input_pointer[10]) and is_hex(input_pointer[11]) {
                        apply(escape_code_of_hex(input_pointer[8], input_pointer[9], input_pointer[10], input_pointer[11]));
                        close();
                    } else {
                        apply(escape_code_of_not_hex(input_pointer[8], input_pointer[9], input_pointer[10], input_pointer[11]));
                        close();
                    }
                }
                if program::second_code >= 56320u32 and program::second_code <= 57343u32 {
                    step_until(statement(11).entry);
                    have integer::power_of_two(8) == 256 by { close(); }
                    have integer::power_of_two(9) == 512 by { close(); }
                    have integer::power_of_two(10) == 1024 by { close(); }
                    apply(integer::uint32_and_low_mask(at(statement(8).exit, program::first_code), 1023u32, 10));
                    apply(integer::nonnegative_remainder_from_reconstruction(to_integer(at(statement(8).exit, program::first_code)), 1024, 54, to_integer(at(statement(8).exit, program::first_code)) - 55296));
                    have to_integer(at(statement(8).exit, program::first_code) & 1023u32) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296 by { close(); }
                    apply(integer::uint32_and_low_mask(at(statement(10).statement(5).exit, program::second_code), 1023u32, 10));
                    apply(integer::nonnegative_remainder_from_reconstruction(to_integer(at(statement(10).statement(5).exit, program::second_code)), 1024, 55, to_integer(at(statement(10).statement(5).exit, program::second_code)) - 56320));
                    have to_integer(at(statement(10).statement(5).exit, program::second_code) & 1023u32) == escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) - 56320 by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code) & 1023u32) <= 1023 by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code) & 1023u32) * 1024 < 4294967296 by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code) & 1023u32) * integer::power_of_two(10) < 4294967296 by { rewrite(integer::power_of_two(10), 1024); }
                    apply(integer::uint32_shift_left_exact(at(statement(8).exit, program::first_code) & 1023u32, 10));
                    have to_integer((at(statement(8).exit, program::first_code) & 1023u32) << 10) == 1024 * (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296) by { close(); }
                    apply(integer::uint32_or_low_bits((at(statement(8).exit, program::first_code) & 1023u32) << 10, at(statement(10).statement(5).exit, program::second_code) & 1023u32, 10, escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296));
                    have to_integer((at(statement(8).exit, program::first_code) & 1023u32) << 10 | at(statement(10).statement(5).exit, program::second_code) & 1023u32) == 1024 * (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296) + (escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) - 56320) by { close(); }
                    apply(integer::uint32_add_to_integer(65536u32, (at(statement(8).exit, program::first_code) & 1023u32) << 10 | at(statement(10).statement(5).exit, program::second_code) & 1023u32));
                    have to_integer((65536u32 + ((at(statement(8).exit, program::first_code) & 1023u32) << 10 | at(statement(10).statement(5).exit, program::second_code) & 1023u32))) == 65536 + 1024 * (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296) + (escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) - 56320) by { close(); }
                    have to_integer((65536u32 + ((at(statement(8).exit, program::first_code) & 1023u32) << 10 | at(statement(10).statement(5).exit, program::second_code) & 1023u32)) as uint64) == to_integer((65536u32 + ((at(statement(8).exit, program::first_code) & 1023u32) << 10 | at(statement(10).statement(5).exit, program::second_code) & 1023u32))) by { close(); }
                    have pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))) == 65536 + 1024 * (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) - 55296) + (escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) - 56320) by { close(); }
                    have to_integer(program::codepoint) == pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))) by { close(); }
                    have 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319 by { close(); }
                    have 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 by { close(); }
                    have 65536 <= to_integer(program::codepoint) and to_integer(program::codepoint) <= 1114111 by { close(); }
                    have to_integer(at(statement(10).statement(7).exit, program::codepoint)) == pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))) by { close(); }
                    step_until(function.exit);
                    have output_pointer[0] == old(output_pointer[0]) + 4u64 by { close(); }
                    have integer::power_of_two(4) == 16 by { close(); }
                    have integer::power_of_two(6) == 64 by { close(); }
                    have integer::power_of_two(8) == 256 by { close(); }
                    have 0 <= pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))) by { close(); }
                    apply(integer::uint64_shift_right_bits(at(statement(10).statement(7).exit, program::codepoint), 6));
                    have to_integer((at(statement(10).statement(7).exit, program::codepoint) >> 6)) == truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64) by { close(); }
                    apply(integer::uint64_shift_right_bits((at(statement(10).statement(7).exit, program::codepoint) >> 6), 6));
                    apply(quotient_64_then_64(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])))));
                    have to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)) == truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 4096) by { close(); }
                    apply(integer::uint64_shift_right_bits(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6), 6));
                    apply(quotient_4096_then_64(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])))));
                    have to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6)) == truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144) by { close(); }
                    apply(integer::truncation_identity(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144));
                    apply(integer::nonnegative_dividend_remainder(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144));
                    have to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6)) <= 4 by { close(); }
                    apply(continuation_byte(at(statement(10).statement(7).exit, program::codepoint)));
                    apply(integer::nonnegative_dividend_remainder(to_integer(at(statement(10).statement(7).exit, program::codepoint)), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer(at(statement(10).statement(7).exit, program::codepoint)), 64));
                    have to_integer((at(statement(10).statement(7).exit, program::codepoint) | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer(((at(statement(10).statement(7).exit, program::codepoint) | 128u64) & 191u64) as uint8) == to_integer((at(statement(10).statement(7).exit, program::codepoint) | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer(at(statement(10).statement(7).exit, program::codepoint)), 64) == truncating_remainder(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64) by { rewrite(to_integer(at(statement(10).statement(7).exit, program::codepoint)), pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])))); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[3])) == 128 + truncating_remainder(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64) by { close(); }
                    apply(continuation_byte((at(statement(10).statement(7).exit, program::codepoint) >> 6)));
                    apply(integer::nonnegative_dividend_remainder(to_integer((at(statement(10).statement(7).exit, program::codepoint) >> 6)), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer((at(statement(10).statement(7).exit, program::codepoint) >> 6)), 64));
                    have to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) | 128u64) & 191u64) as uint8) == to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer((at(statement(10).statement(7).exit, program::codepoint) >> 6)), 64) == truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64), 64) by { rewrite(to_integer((at(statement(10).statement(7).exit, program::codepoint) >> 6)), truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64)); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64), 64) by { close(); }
                    apply(continuation_byte(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)));
                    apply(integer::nonnegative_dividend_remainder(to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)), 64));
                    have to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer(((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) | 128u64) & 191u64) as uint8) == to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)), 64) == truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 4096), 64) by { rewrite(to_integer(((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6)), truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 4096)); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 4096), 64) by { close(); }
                    have to_integer(240u64) == integer::power_of_two(4) * 15 by { close(); }
                    apply(integer::uint64_or_low_bits(240u64, (((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6), 4, 15));
                    apply(integer::uint64_or_commute(240u64, (((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6)));
                    have to_integer((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6) | 240u64) == 240 + truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144) by { close(); }
                    apply(integer::uint64_and_low_mask_keep((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6) | 240u64, 255u64, 8));
                    have to_integer((((((at(statement(10).statement(7).exit, program::codepoint) >> 6) >> 6) >> 6) | 240u64) & 255u64) as uint8) == 240 + truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144) by { close(); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 240 + truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144) by { close(); }
                    have 56320 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 57343 implies false by {
                        intro() {
                            have 56320 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                            deduce(56320 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319);
                        }
                    }
                    have (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 55296 or 57343 < escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))) implies false by {
                        intro() {
                            if escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 55296 {
                                deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 55296, 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                            } else {
                                have 57343 < escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                                deduce(57343 < escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319);
                            }
                        }
                    }
                    have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128 implies false by {
                        intro() { deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128, 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                    }
                    have 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 implies false by {
                        intro() {
                            have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 by { close(); }
                            deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048, 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                        }
                    }
                    have 12 <= to_integer(old(input_end - input_pointer)) by { close(); }
                    have to_integer(old(input_end - input_pointer)) < 12 implies false by {
                        intro() { close(); }
                    }
                    have old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 by { close(); }
                    have result == 12 and output_pointer[0] == old(output_pointer[0]) + 4u64 and to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 240 + truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 262144) and to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 4096), 64) and to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(truncating_quotient(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64), 64) and to_integer((let written: uint8* = old(output_pointer[0]); written[3])) == 128 + truncating_remainder(pair_code(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11]))), 64) by { close(); }
                } else {
                    if program::second_code < 56320u32 {
                        step_until(function.exit);
                        have escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) < 56320 by { close(); }
                        have 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319 and 12 <= to_integer(old(input_end - input_pointer)) and old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 implies false by { intro() { close(); } }
                    } else {
                        step_until(function.exit);
                        have 57343 < escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) by { close(); }
                        have 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319 and 12 <= to_integer(old(input_end - input_pointer)) and old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 implies false by { intro() { close(); } }
                    }
                }
            } else {
                if input_pointer[6] == 92u8 {
                    step_until(function.exit);
                    have old(input_pointer[7]) != 117u8 by { close(); }
                            have 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319 and 12 <= to_integer(old(input_end - input_pointer)) and old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 implies false by { intro() { close(); } }
                } else {
                    step_until(function.exit);
                    have old(input_pointer[6]) != 92u8 by { close(); }
                            have 55296 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) <= 56319 and 12 <= to_integer(old(input_end - input_pointer)) and old(input_pointer[6]) == 92u8 and old(input_pointer[7]) == 117u8 and 56320 <= escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) and escape_code(old(input_pointer[8]), old(input_pointer[9]), old(input_pointer[10]), old(input_pointer[11])) <= 57343 implies false by { intro() { close(); } }
                }
            }
        }
    } else {
        apply(escape_code_range(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
        have to_integer(program::first_code) <= 65535 by { close(); }
        if program::first_code < 55296u32 {
            have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296 by { close(); }
            have 56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 implies false by {
                intro() {
                    have 56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                    deduce(56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]), escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296);
                }
            }
            have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 implies false by {
                intro() {
                    have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                    deduce(55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]), escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296);
                }
            }
            have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 implies false by {
                intro() {
                    have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                    deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                }
            }
            if program::first_code < 128u32 {
                have (program::first_code as uint64) < 128u64 by { close(); }
                step_until(function.exit);
                have output_pointer[0] == old(output_pointer[0]) + 1u64 by { close(); }
                have (let written: uint8* = old(output_pointer[0]); written[0]) == ((at(statement(8).exit, program::first_code) as uint64 & 127u64) as uint8) by { close(); }
                have integer::power_of_two(7) == 128 by { close(); }
                apply(integer::uint64_and_low_mask_keep(at(statement(8).exit, program::first_code) as uint64, 127u64, 7));
                have to_integer(((at(statement(8).exit, program::first_code) as uint64 & 127u64) as uint8)) == to_integer(at(statement(8).exit, program::first_code)) by { rewrite(at(statement(8).exit, program::first_code) as uint64 & 127u64, at(statement(8).exit, program::first_code) as uint64);
                    have to_integer(at(statement(8).exit, program::first_code) as uint64) == to_integer(at(statement(8).exit, program::first_code)) by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code) as uint64) <= 127 by { close(); }
                    have to_integer((at(statement(8).exit, program::first_code) as uint64) as uint8) == to_integer(at(statement(8).exit, program::first_code) as uint64) by { close(); }
                    close();
                }
                have to_integer(at(statement(8).exit, program::first_code)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                have to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128 by { close(); }
                have 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 implies false by {
                    intro() {
                        have 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                        deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128, 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                    }
                }
                have 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and (escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 55296 or 57343 < escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))) implies false by {
                    intro() {
                        have 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                        deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128, 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                    }
                }
            } else {
                if program::first_code < 2048u32 {
                    step_until(function.exit);
                    have output_pointer[0] == old(output_pointer[0]) + 2u64 by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code) as uint64) == to_integer(at(statement(8).exit, program::first_code)) by { close(); }
                    apply(continuation_byte(at(statement(8).exit, program::first_code) as uint64));
                    apply(integer::nonnegative_dividend_remainder(to_integer(at(statement(8).exit, program::first_code) as uint64), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer(at(statement(8).exit, program::first_code) as uint64), 64));
                    have to_integer((at(statement(8).exit, program::first_code) as uint64 | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64 | 128u64) & 191u64) as uint8) == to_integer((at(statement(8).exit, program::first_code) as uint64 | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer(at(statement(8).exit, program::first_code) as uint64), 64) == truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { rewrite(to_integer(at(statement(8).exit, program::first_code) as uint64), escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64 | 128u64) & 191u64) as uint8) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    have integer::power_of_two(5) == 32 by { close(); }
                    have integer::power_of_two(6) == 64 by { close(); }
                    have integer::power_of_two(8) == 256 by { close(); }
                    apply(integer::uint64_shift_right_bits((at(statement(8).exit, program::first_code) as uint64), 6));
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)) == truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    apply(integer::truncation_identity(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                    apply(integer::nonnegative_dividend_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                    have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 by { close(); }
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)) <= 31 by { close(); }
                    have to_integer(192u64) == integer::power_of_two(5) * 6 by { close(); }
                    apply(integer::uint64_or_low_bits(192u64, ((at(statement(8).exit, program::first_code) as uint64) >> 6), 5, 6));
                    apply(integer::uint64_or_commute(192u64, ((at(statement(8).exit, program::first_code) as uint64) >> 6)));
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6) | 192u64) == 192 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    apply(integer::uint64_and_low_mask_keep(((at(statement(8).exit, program::first_code) as uint64) >> 6) | 192u64, 255u64, 8));
                    have to_integer(((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 192u64) & 255u64) as uint8) == 192 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 192 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                } else {
                    step_until(function.exit);
                    have output_pointer[0] == old(output_pointer[0]) + 3u64 by { close(); }
                    have to_integer(at(statement(8).exit, program::first_code)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                    have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 65536 by { close(); }
                    have integer::power_of_two(4) == 16 by { close(); }
                    have integer::power_of_two(6) == 64 by { close(); }
                    have integer::power_of_two(8) == 256 by { close(); }
                    have to_integer((at(statement(8).exit, program::first_code) as uint64)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                    apply(integer::uint64_shift_right_bits((at(statement(8).exit, program::first_code) as uint64), 6));
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)) == truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    apply(integer::uint64_shift_right_bits(((at(statement(8).exit, program::first_code) as uint64) >> 6), 6));
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) == truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { close(); }
                    apply(integer::truncation_identity(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                    apply(integer::nonnegative_dividend_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                    apply(integer::positive_divisor_remainder_upper(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                    apply(integer::truncation_identity(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                    have 0 <= truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    apply(integer::nonnegative_dividend_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                    apply(integer::positive_divisor_remainder_upper(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                    have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) == truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) * 4096 + (64 * truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)) by { close(); }
                    apply(integer::nonnegative_quotient_from_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096, truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64), 64 * truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)));
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) == truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) <= 15 by { close(); }
                    apply(continuation_byte((at(statement(8).exit, program::first_code) as uint64)));
                    apply(integer::nonnegative_dividend_remainder(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64));
                    have to_integer(((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) as uint8) == to_integer(((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64) == truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { rewrite(to_integer((at(statement(8).exit, program::first_code) as uint64)), escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                    apply(continuation_byte(((at(statement(8).exit, program::first_code) as uint64) >> 6)));
                    apply(integer::nonnegative_dividend_remainder(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64));
                    apply(integer::positive_divisor_remainder_upper(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64));
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) <= 255 by { close(); }
                    have to_integer(((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) as uint8) == to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) by { close(); }
                    have truncating_remainder(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64) == truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { rewrite(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { close(); }
                    have to_integer(224u64) == integer::power_of_two(4) * 14 by { close(); }
                    apply(integer::uint64_or_low_bits(224u64, (((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6), 4, 14));
                    apply(integer::uint64_or_commute(224u64, (((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)));
                    have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                    apply(integer::uint64_and_low_mask_keep((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64, 255u64, 8));
                    have to_integer((((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64) & 255u64) as uint8) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                    have to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                    have 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                    have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128 implies false by {
                        intro() { deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128, 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                    }
                    have 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 implies false by {
                        intro() {
                            have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 by { close(); }
                            deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048, 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                        }
                    }
                    have output_pointer[0] == old(output_pointer[0]) + 3u64 and to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) and to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) and to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                }
            }
        } else {
            if program::first_code <= 57343u32 {
                have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 by { close(); }
                have 56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 implies false by {
                    intro() {
                        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 by { close(); }
                        deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319, 56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                    }
                }
                have (escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296 or 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5])) implies false by {
                    intro() {
                        if escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296 {
                            deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 55296, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                        } else {
                            have 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                            deduce(57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]), escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343);
                        }
                    }
                }
                have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 128 implies false by {
                    intro() { deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 128, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5])); }
                }
                have 128 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048 implies false by {
                    intro() {
                        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048 by { close(); }
                        deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) < 2048, 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                    }
                }
                finish();
            } else {
                have 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) by { close(); }
                have 56320 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 implies false by {
                    intro() {
                        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 by { close(); }
                        deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343, 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                    }
                }
                have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 implies false by {
                    intro() {
                        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319 by { close(); }
                        deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 56319, 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                    }
                }
                have 55296 <= escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) and escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 implies false by {
                    intro() {
                        have escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343 by { close(); }
                        deduce(escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]) <= 57343, 57343 < escape_code(input_pointer[2], input_pointer[3], input_pointer[4], input_pointer[5]));
                    }
                }
                have (program::first_code as uint64) < 65536u64 by { close(); }
                branch {
                    true => { have false by { close(); } }
                    false => { }
                }
                step_until(function.exit);
                have output_pointer[0] == old(output_pointer[0]) + 3u64 by { close(); }
                have to_integer(at(statement(8).exit, program::first_code)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 65536 by { close(); }
                have integer::power_of_two(4) == 16 by { close(); }
                have integer::power_of_two(6) == 64 by { close(); }
                have integer::power_of_two(8) == 256 by { close(); }
                have to_integer((at(statement(8).exit, program::first_code) as uint64)) == escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                apply(integer::uint64_shift_right_bits((at(statement(8).exit, program::first_code) as uint64), 6));
                have to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)) == truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                apply(integer::uint64_shift_right_bits(((at(statement(8).exit, program::first_code) as uint64) >> 6), 6));
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) == truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { close(); }
                apply(integer::truncation_identity(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                apply(integer::nonnegative_dividend_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                apply(integer::positive_divisor_remainder_upper(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64));
                apply(integer::truncation_identity(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                have 0 <= truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                apply(integer::nonnegative_dividend_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                apply(integer::positive_divisor_remainder_upper(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64));
                have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) == truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) * 4096 + (64 * truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)) by { close(); }
                apply(integer::nonnegative_quotient_from_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096, truncating_quotient(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64), 64 * truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)));
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) == truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)) <= 15 by { close(); }
                apply(continuation_byte((at(statement(8).exit, program::first_code) as uint64)));
                apply(integer::nonnegative_dividend_remainder(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64));
                apply(integer::positive_divisor_remainder_upper(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64));
                have to_integer(((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) <= 255 by { close(); }
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) as uint8) == to_integer(((at(statement(8).exit, program::first_code) as uint64) | 128u64) & 191u64) by { close(); }
                have truncating_remainder(to_integer((at(statement(8).exit, program::first_code) as uint64)), 64) == truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { rewrite(to_integer((at(statement(8).exit, program::first_code) as uint64)), escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                have to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
                apply(continuation_byte(((at(statement(8).exit, program::first_code) as uint64) >> 6)));
                apply(integer::nonnegative_dividend_remainder(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64));
                apply(integer::positive_divisor_remainder_upper(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64));
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) <= 255 by { close(); }
                have to_integer(((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) as uint8) == to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) | 128u64) & 191u64) by { close(); }
                have truncating_remainder(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), 64) == truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { rewrite(to_integer(((at(statement(8).exit, program::first_code) as uint64) >> 6)), truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64)); }
                have to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) by { close(); }
                have to_integer(224u64) == integer::power_of_two(4) * 14 by { close(); }
                apply(integer::uint64_or_low_bits(224u64, (((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6), 4, 14));
                apply(integer::uint64_or_commute(224u64, (((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6)));
                have to_integer((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                apply(integer::uint64_and_low_mask_keep((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64, 255u64, 8));
                have to_integer((((((at(statement(8).exit, program::first_code) as uint64) >> 6) >> 6) | 224u64) & 255u64) as uint8) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                have to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) by { close(); }
                have 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) by { close(); }
                have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128 implies false by {
                    intro() { deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 128, 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5]))); }
                }
                have 128 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) and escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 implies false by {
                    intro() {
                        have escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048 by { close(); }
                        deduce(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])) < 2048, 2048 <= escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])));
                    }
                }
                have output_pointer[0] == old(output_pointer[0]) + 3u64 and to_integer((let written: uint8* = old(output_pointer[0]); written[0])) == 224 + truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 4096) and to_integer((let written: uint8* = old(output_pointer[0]); written[1])) == 128 + truncating_remainder(truncating_quotient(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64), 64) and to_integer((let written: uint8* = old(output_pointer[0]); written[2])) == 128 + truncating_remainder(escape_code(old(input_pointer[2]), old(input_pointer[3]), old(input_pointer[4]), old(input_pointer[5])), 64) by { close(); }
            }
        }
    }
}
