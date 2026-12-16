import click::bytes;
import click::integer;
verifying "parse.rs";

theorem digit_value(b: uint8) {
    requires 48u8 <= b and b <= 57u8;
    ensures to_integer(((b - 48u8) as uint8) as uint32) == to_integer(b) - 48 by {
        have 0 <= (b as int32) - 48;
        have (b as int32) - 48 <= 9;
        have to_integer((b as int32) - 48) == to_integer(b) - 48;
        have to_integer((b - 48u8) as uint8) == to_integer(b) - 48;
        close();
    }
}

// The specification uses mathematical integers, even for overflowing prefixes.
theorem extend(data: uint8[], i: uint64) {
    requires i < 18446744073709551615u64;
    ensures bytes::decimal_value(data, i + 1u64) == bytes::decimal_value(data, i) * 10 + (to_integer(data[i]) - 48) by {
        reveal(bytes::decimal_value(data, i + 1u64));
        close();
    }
}

// A successful step preserves every previous prefix and checks the new one.
theorem advance(data: uint8[], i: uint64, n: uint64) {
    requires n == i + 1u64;
    requires i < 18446744073709551615u64;
    requires bytes::decimal_u32_prefix(data, i);
    requires 48u8 <= data[i] and data[i] <= 57u8;
    requires bytes::decimal_value(data, i + 1u64) <= 4294967295;
    ensures bytes::decimal_u32_prefix(data, n) by {
        reveal(bytes::decimal_u32_prefix(data, i));
        reveal(bytes::decimal_u32_prefix(data, n));
        have forall (k: uint64) { k < n implies bytes::ascii_digit(data[k]) and bytes::decimal_value(data, k + 1u64) <= 4294967295 } by {
            intro(k) { intro() {
                    if k < i {
                        instantiate(forall (j: uint64) { j < i implies bytes::ascii_digit(data[j]) and bytes::decimal_value(data, j + 1u64) <= 4294967295 }, k);
                        close();
                    } else {
                        have k == i;
                        rewrite(k, i);
                        reveal(bytes::ascii_digit(data[i]));
                        close();
                    }
                } }
        }
        close();
    }
}

theorem empty_decimal(data: uint8[], n: uint64) {
    requires n == 0u64;
    ensures not bytes::valid_decimal_u32(data, n) by {
        reveal(bytes::valid_decimal_u32(data, n));
        if bytes::valid_decimal_u32(data, n) { close(); } else { close(); }
    }
}

// An invalid byte or overflowing prefix rules out every possible suffix.
theorem bad_decimal(data: uint8[], n: uint64, i: uint64) {
    requires i < n;
    requires not (48u8 <= data[i] and data[i] <= 57u8) or 4294967295 < bytes::decimal_value(data, i + 1u64);
    ensures not bytes::valid_decimal_u32(data, n) by {
        if bytes::valid_decimal_u32(data, n) {
            reveal(bytes::valid_decimal_u32(data, n));
            reveal(bytes::decimal_u32_prefix(data, n));
            instantiate(forall (j: uint64) { j < n implies bytes::ascii_digit(data[j]) and bytes::decimal_value(data, j + 1u64) <= 4294967295 }, i);
            have bytes::ascii_digit(data[i]);
            reveal(bytes::ascii_digit(data[i]));
            have bytes::decimal_value(data, i + 1u64) <= 4294967295;
            close();
        } else { close(); }
    }
}

theorem finish(data: uint8[], n: uint64, i: uint64, v: uint32) {
    requires n != 0u64;
    requires i == n;
    requires bytes::decimal_u32_prefix(data, i);
    requires to_integer(v) == bytes::decimal_value(data, i);
    ensures bytes::valid_decimal_u32(data, n) by {
        reveal(bytes::valid_decimal_u32(data, n));
        have bytes::decimal_u32_prefix(data, n) by {
            reveal(bytes::decimal_u32_prefix(data, i));
            reveal(bytes::decimal_u32_prefix(data, n));
            have forall (k: uint64) { k < n implies bytes::ascii_digit(data[k]) and bytes::decimal_value(data, k + 1u64) <= 4294967295 } by {
                intro(k) { intro() {
                        have k < i;
                        instantiate(forall (j: uint64) { j < i implies bytes::ascii_digit(data[j]) and bytes::decimal_value(data, j + 1u64) <= 4294967295 }, k);
                        close();
                    } }
            }
            close();
        }
        close();
    }
    ensures to_integer(v) == bytes::decimal_value(data, n) by { rewrite(n, i); close(); }
}

fn parse_u32(s: &str) -> Option<u32> {
    views *s;
    ensures result == Option<u32>::None implies not bytes::valid_decimal_u32(old(s.as_ptr()), s.len());
    ensures result != Option<u32>::None implies bytes::valid_decimal_u32(old(s.as_ptr()), s.len());
    ensures forall (v: u32) { result == Option<u32>::Some(v) implies to_integer(v) == bytes::decimal_value(old(s.as_ptr()), s.len()) };
} by {
    have bytes::decimal_value(s.as_ptr(), 0u64) == 0 by { reveal(bytes::decimal_value(s.as_ptr(), 0u64)); close(); }
    have bytes::decimal_u32_prefix(s.as_ptr(), 0u64) by {
        reveal(bytes::decimal_u32_prefix(s.as_ptr(), 0u64));
        close();
    }
    if s.len() == 0u64 {
        apply(empty_decimal(old(s.as_ptr()), s.len()));
        step_until(function.exit);
    } else {
        step_until(loop(0).entry);
        loop {
            decreases bytes.len() - i;
            invariant i <= bytes.len();
            invariant bytes.len() == s.len();
            invariant to_integer(value) == bytes::decimal_value(old(s.as_ptr()), i);
            invariant bytes::decimal_u32_prefix(old(s.as_ptr()), i);
            maintain by {
                step_until(read(0).entry); step();
                have i < 18446744073709551615u64;
                apply(extend(old(s.as_ptr()), i));
                step_until(statement(4).statement(1).call(u8::is_ascii_digit, 0).entry); step();
                have b == old(s[i]);
                have i < s.len();
                if statement(4).statement(1).call(u8::is_ascii_digit, 0).result {
                    have b == bytes[i];
                    have bytes::ascii_digit(b);
                    reveal(bytes::ascii_digit(b));
                    have bytes::ascii_digit(bytes[i]);
                    reveal(bytes::ascii_digit(bytes[i]));
                    have 48u8 <= bytes[i];
                    apply(digit_value(b));
                    have to_integer(((b - 48u8) as u8) as u32) == to_integer(bytes[i]) - 48;
                    reveal(click::rust::u32::checked_mul(value, 10u32));
                    step_until(statement(4).statement(2).call(u32::checked_mul, 0).entry); step();
                    match statement(4).statement(2).call(u32::checked_mul, 0).result {
                        Option::None => {
                            have not (to_integer(value) * 10 <= 4294967295) by {
                                if to_integer(value) * 10 <= 4294967295 {
                                    have click::rust::u32::checked_mul(value, 10u32) == Option<u32>::Some(value * 10u32);
                                    close();
                                } else { close(); }
                            }
                            have 4294967295 < to_integer(value) * 10;
                            have 0 <= to_integer(b) - 48;
                            have bytes::decimal_value(old(s.as_ptr()), i + 1u64) == to_integer(value) * 10 + (to_integer(b) - 48);
                            apply(integer::add_one_le_of_lt(4294967295, to_integer(value) * 10));
                            apply(integer::add_le(4294967295 + 1, to_integer(value) * 10, 0, to_integer(b) - 48));
                            apply(integer::lt_of_add_one_le(4294967295, to_integer(value) * 10 + (to_integer(b) - 48)));
                            have 4294967295 < bytes::decimal_value(old(s.as_ptr()), i + 1u64);
                            apply(bad_decimal(old(s.as_ptr()), s.len(), i));
                            step_until(function.exit);
                        },
                        Option::Some(product) => {
                            have to_integer(value) * 10 <= 4294967295 by {
                                if to_integer(value) * 10 <= 4294967295 { close(); } else {
                                    have click::rust::u32::checked_mul(value, 10u32) == Option<u32>::None;
                                    close();
                                }
                            }
                            have click::rust::u32::checked_mul(value, 10u32) == Option<u32>::Some(value * 10u32);
                            apply(integer::uint32_mul_guard_of_integer_bound(value, 10u32));
                            apply(integer::uint32_multiply_to_integer(value, 10u32));
                            have to_integer(product) == to_integer(value) * 10;
                            reveal(click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32));
                            step_until(statement(4).statement(2).call(u32::checked_add, 0).entry); step();
                            match statement(4).statement(2).call(u32::checked_add, 0).result {
                                Option::None => {
                                    have click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32) == Option<u32>::None;
                                    have not (to_integer(product) + to_integer(((b - 48u8) as u8) as u32) <= 4294967295) by {
                                        if to_integer(product) + to_integer(((b - 48u8) as u8) as u32) <= 4294967295 {
                                            have click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32) == Option<u32>::Some(product + (((b - 48u8) as u8) as u32));
                                            close();
                                        } else { close(); }
                                    }
                                    have 4294967295 < to_integer(product) + to_integer(((b - 48u8) as u8) as u32);
                                    have bytes::decimal_value(old(s.as_ptr()), i + 1u64) == to_integer(product) + to_integer(((b - 48u8) as u8) as u32);
                                    have 4294967295 < bytes::decimal_value(old(s.as_ptr()), i + 1u64);
                                    apply(bad_decimal(old(s.as_ptr()), s.len(), i));
                                    step_until(function.exit);
                                },
                                Option::Some(sum) => {
                                    have click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32) == Option<u32>::Some(sum);
                                    have to_integer(product) + to_integer(((b - 48u8) as u8) as u32) <= 4294967295 by {
                                        if to_integer(product) + to_integer(((b - 48u8) as u8) as u32) <= 4294967295 { close(); } else {
                                            have click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32) == Option<u32>::None;
                                            close();
                                        }
                                    }
                                    have click::rust::u32::checked_add(product, ((b - 48u8) as u8) as u32) == Option<u32>::Some(product + (((b - 48u8) as u8) as u32));
                                    apply(integer::uint32_add_to_integer(product, ((b - 48u8) as u8) as u32));
                                    have to_integer(sum) == to_integer(product) + to_integer(((b - 48u8) as u8) as u32);
                                    have to_integer(((b - 48u8) as u8) as u32) == to_integer(bytes[i]) - 48;
                                    have to_integer(sum) == to_integer(product) + (to_integer(bytes[i]) - 48);
                                    have to_integer(sum) == to_integer(value) * 10 + (to_integer(bytes[i]) - 48);
                                    have to_integer(value) == bytes::decimal_value(old(s.as_ptr()), i);
                                    have bytes::decimal_value(old(s.as_ptr()), i + 1u64) == bytes::decimal_value(old(s.as_ptr()), i) * 10 + (to_integer(bytes[i]) - 48);
                                    have to_integer(sum) == bytes::decimal_value(old(s.as_ptr()), i + 1u64);
                                    have bytes::decimal_value(old(s.as_ptr()), i + 1u64) <= 4294967295;
                                    have b == old(s[i]);
                                    have 48u8 <= old(s[i]) and old(s[i]) <= 57u8;
                                    apply(advance(old(s.as_ptr()), i, i + 1u64));
                                    step_until(assignment(i, 1).entry);
                                    have value == sum;
                                    step();
                                }
                            }
                        }
                    }
                } else {
                    have not bytes::ascii_digit(b);
                    reveal(bytes::ascii_digit(b));
                    have not (48u8 <= b and b <= 57u8);
                    have not (48u8 <= old(s[i]) and old(s[i]) <= 57u8) by {
                        if 48u8 <= old(s[i]) and old(s[i]) <= 57u8 {
                            have 48u8 <= b and b <= 57u8;
                            close();
                        } else { close(); }
                    }
                    apply(bad_decimal(old(s.as_ptr()), s.len(), i));
                    step_until(function.exit);
                }
            }
        }
        have i == s.len();
        apply(finish(old(s.as_ptr()), s.len(), i, value));
        step_until(function.exit);
    }
}
