verifying "cJSON.c";

function is_hex(c: uint8) -> Bool {
    (48 <= c and c <= 57) or (65 <= c and c <= 70) or (97 <= c and c <= 102)
}

function hex_value(c: uint8) -> Integer {
    if 48 <= c and c <= 57 { to_integer(c) - 48 }
    else { if 65 <= c and c <= 70 { to_integer(c) - 55 } else { to_integer(c) - 87 } }
}

theorem decimal_digit(c: uint8) {
    requires 48 <= c and c <= 57;
    ensures is_hex(c) by {
        reveal(is_hex(c));
        close();
    }
    ensures hex_value(c) == to_integer(c) - 48 by {
        reveal(hex_value(c));
        have 1 == (if 48 <= c { if c <= 57 { 1 } else { 0 } } else { 0 }) by { close(); }
        close();
    }
}

theorem upper_hex_digit(c: uint8) {
    requires 65 <= c and c <= 70;
    ensures is_hex(c) by {
        reveal(is_hex(c));
        have 48 <= c by { close(); }
        have not (c <= 57) by { close(); }
        close();
    }
    ensures hex_value(c) == to_integer(c) - 55 by {
        reveal(hex_value(c));
        have 48 <= c by { close(); }
        have not (c <= 57) by { close(); }
        have 0 == (if 48 <= c { if c <= 57 { 1 } else { 0 } } else { 0 }) by { close(); }
        have 1 == (if 65 <= c { if c <= 70 { 1 } else { 0 } } else { 0 }) by { close(); }
        close();
    }
}

theorem lower_hex_digit(c: uint8) {
    requires 97 <= c and c <= 102;
    ensures is_hex(c) by {
        reveal(is_hex(c));
        have 48 <= c by { close(); }
        have not (c <= 57) by { close(); }
        have 65 <= c by { close(); }
        have not (c <= 70) by { close(); }
        close();
    }
    ensures hex_value(c) == to_integer(c) - 87 by {
        reveal(hex_value(c));
        have 48 <= c by { close(); }
        have not (c <= 57) by { close(); }
        have 65 <= c by { close(); }
        have not (c <= 70) by { close(); }
        have 0 == (if 48 <= c { if c <= 57 { 1 } else { 0 } } else { 0 }) by { close(); }
        have 0 == (if 65 <= c { if c <= 70 { 1 } else { 0 } } else { 0 }) by { close(); }
        close();
    }
}

theorem not_hex_digit(c: uint8) {
    requires not (48 <= c and c <= 57);
    requires not (65 <= c and c <= 70);
    requires not (97 <= c and c <= 102);
    ensures not is_hex(c) by {
        reveal(is_hex(c));
        if c < 48 {
            have not (48 <= c) by { close(); }
            have not (65 <= c) by { close(); }
            have not (97 <= c) by { close(); }
            close();
        } else {
            have 48 <= c by { close(); }
            have not (c <= 57) by { close(); }
            if c < 65 {
                have not (65 <= c) by { close(); }
                have not (97 <= c) by { close(); }
                close();
            } else {
                have 65 <= c by { close(); }
                have not (c <= 70) by { close(); }
                if c < 97 {
                    have not (97 <= c) by { close(); }
                    close();
                } else {
                    have 97 <= c by { close(); }
                    have not (c <= 102) by { close(); }
                    close();
                }
            }
        }
    }
}


theorem hex_value_range(c: uint8) {
    requires is_hex(c);
    ensures 0 <= hex_value(c) and hex_value(c) <= 15 by {
        if 48 <= c and c <= 57 {
            apply(decimal_digit(c));
            close();
        } else {
            if 65 <= c and c <= 70 {
                apply(upper_hex_digit(c));
                close();
            } else {
                if 97 <= c and c <= 102 {
                    apply(lower_hex_digit(c));
                    close();
                } else {
                    apply(not_hex_digit(c));
                    close();
                }
            }
        }
    }
}

uint32 parse_hex4(const uint8 * const input) {
    views input[0..4];
    ensures not (is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3])) implies result == 0;
    ensures is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) implies
        to_integer(result) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]);
} by {
    step();
    step();
    step();
    step();
    step();
    loop {
        decreases 4 - to_integer(i);
        invariant (i == 0u64 and h == 0u32)
            or (i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0]))
            or (i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]))
            or (i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]))
            or (i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]));
        maintain by {
            if 48 <= input[i] and input[i] <= 57 {
                finish();
                if i == 0u64 {
                    have at(loop(0).head, h) == 0u32 by { close(); }
                    have 48 <= input[0] and input[0] <= 57 by { close(); }
                    apply(decimal_digit(input[0]));
                    step_until(loop.back_edge);
                    have i == 1u64 by { close(); }
                    have to_integer((input[0] as uint32 - 48u32)) == hex_value(input[0]) by { close(); }
                    have to_integer(at(loop(0).head, h) + (input[0] as uint32 - 48u32)) == 0 + hex_value(input[0]) by { close(); }
                    have 0 <= to_integer(at(loop(0).head, h) + (input[0] as uint32 - 48u32)) * 16 by { close(); }
                    have to_integer(at(loop(0).head, h) + (input[0] as uint32 - 48u32)) * 16 <= 4294967295 by { close(); }
                    have to_integer((at(loop(0).head, h) + (input[0] as uint32 - 48u32)) << 4u32) == to_integer(at(loop(0).head, h) + (input[0] as uint32 - 48u32)) * 16 by { close(); }
                    have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                    have (i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0])) by { close(); }
                } else {
                    finish();
                    if i == 1u64 {
                        have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                        apply(hex_value_range(input[0]));
                        have 48 <= input[1] and input[1] <= 57 by { close(); }
                        apply(decimal_digit(input[1]));
                        step_until(loop.back_edge);
                        have i == 2u64 by { close(); }
                        have to_integer((input[1] as uint32 - 48u32)) == hex_value(input[1]) by { close(); }
                        have to_integer(at(loop(0).head, h) + (input[1] as uint32 - 48u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[1]) by { close(); }
                        have 0 <= to_integer(at(loop(0).head, h) + (input[1] as uint32 - 48u32)) * 16 by { close(); }
                        have to_integer(at(loop(0).head, h) + (input[1] as uint32 - 48u32)) * 16 <= 4294967295 by { close(); }
                        have to_integer((at(loop(0).head, h) + (input[1] as uint32 - 48u32)) << 4u32) == to_integer(at(loop(0).head, h) + (input[1] as uint32 - 48u32)) * 16 by { close(); }
                        have h == (at(loop(0).head, h) + (input[1] as uint32 - 48u32)) << 4u32 by { close(); }
                        have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                        have (i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1])) by { close(); }
                    } else {
                        finish();
                        if i == 2u64 {
                            have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                            apply(hex_value_range(input[0]));
                            apply(hex_value_range(input[1]));
                            have 48 <= input[2] and input[2] <= 57 by { close(); }
                            apply(decimal_digit(input[2]));
                            step_until(loop.back_edge);
                            have i == 3u64 by { close(); }
                            have to_integer((input[2] as uint32 - 48u32)) == hex_value(input[2]) by { close(); }
                            have to_integer(at(loop(0).head, h) + (input[2] as uint32 - 48u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[2]) by { close(); }
                            have 0 <= to_integer(at(loop(0).head, h) + (input[2] as uint32 - 48u32)) * 16 by { close(); }
                            have to_integer(at(loop(0).head, h) + (input[2] as uint32 - 48u32)) * 16 <= 4294967295 by { close(); }
                            have to_integer((at(loop(0).head, h) + (input[2] as uint32 - 48u32)) << 4u32) == to_integer(at(loop(0).head, h) + (input[2] as uint32 - 48u32)) * 16 by { close(); }
                            have h == (at(loop(0).head, h) + (input[2] as uint32 - 48u32)) << 4u32 by { close(); }
                            have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                            have (i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2])) by { close(); }
                        } else {
                            finish();
                            have i <= 3u64 by { close(); }
                            have 1u64 <= i by { close(); }
                            have 2u64 <= i by { close(); }
                            have 3u64 <= i by { close(); }
                            have i == 3u64 by { close(); }
                            have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                            apply(hex_value_range(input[0]));
                            apply(hex_value_range(input[1]));
                            apply(hex_value_range(input[2]));
                            have 48 <= input[3] and input[3] <= 57 by { close(); }
                            apply(decimal_digit(input[3]));
                            step_until(loop.back_edge);
                            have i == 4u64 by { close(); }
                            have to_integer((input[3] as uint32 - 48u32)) == hex_value(input[3]) by { close(); }
                            have to_integer(at(loop(0).head, h) + (input[3] as uint32 - 48u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[3]) by { close(); }
                            have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) by { close(); }
                            have (i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3])) by { close(); }
                        }
                    }
                }
            } else {
                finish();
                if 65 <= input[i] and input[i] <= 70 {
                    finish();
                    if i == 0u64 {
                        have at(loop(0).head, h) == 0u32 by { close(); }
                        have 65 <= input[0] and input[0] <= 70 by { close(); }
                        apply(upper_hex_digit(input[0]));
                        step_until(loop.back_edge);
                        have i == 1u64 by { close(); }
                        have to_integer((10u32 + input[0] as uint32 - 65u32)) == hex_value(input[0]) by { close(); }
                        have to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 65u32)) == 0 + hex_value(input[0]) by { close(); }
                        have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 65u32)) * 16 by { close(); }
                        have to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 65u32)) * 16 <= 4294967295 by { close(); }
                        have to_integer((at(loop(0).head, h) + (10u32 + input[0] as uint32 - 65u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 65u32)) * 16 by { close(); }
                        have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                        have (i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0])) by { close(); }
                    } else {
                        finish();
                        if i == 1u64 {
                            have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                            apply(hex_value_range(input[0]));
                            have 65 <= input[1] and input[1] <= 70 by { close(); }
                            apply(upper_hex_digit(input[1]));
                            step_until(loop.back_edge);
                            have i == 2u64 by { close(); }
                            have to_integer((10u32 + input[1] as uint32 - 65u32)) == hex_value(input[1]) by { close(); }
                            have to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[1]) by { close(); }
                            have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) * 16 by { close(); }
                            have to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) * 16 <= 4294967295 by { close(); }
                            have to_integer((at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) * 16 by { close(); }
                            have h == (at(loop(0).head, h) + (10u32 + input[1] as uint32 - 65u32)) << 4u32 by { close(); }
                            have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                            have (i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1])) by { close(); }
                        } else {
                            finish();
                            if i == 2u64 {
                                have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                                apply(hex_value_range(input[0]));
                                apply(hex_value_range(input[1]));
                                have 65 <= input[2] and input[2] <= 70 by { close(); }
                                apply(upper_hex_digit(input[2]));
                                step_until(loop.back_edge);
                                have i == 3u64 by { close(); }
                                have to_integer((10u32 + input[2] as uint32 - 65u32)) == hex_value(input[2]) by { close(); }
                                have to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[2]) by { close(); }
                                have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) * 16 by { close(); }
                                have to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) * 16 <= 4294967295 by { close(); }
                                have to_integer((at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) * 16 by { close(); }
                                have h == (at(loop(0).head, h) + (10u32 + input[2] as uint32 - 65u32)) << 4u32 by { close(); }
                                have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                                have (i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2])) by { close(); }
                            } else {
                                finish();
                                have i <= 3u64 by { close(); }
                                have 1u64 <= i by { close(); }
                                have 2u64 <= i by { close(); }
                                have 3u64 <= i by { close(); }
                                have i == 3u64 by { close(); }
                                have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                                apply(hex_value_range(input[0]));
                                apply(hex_value_range(input[1]));
                                apply(hex_value_range(input[2]));
                                have 65 <= input[3] and input[3] <= 70 by { close(); }
                                apply(upper_hex_digit(input[3]));
                                step_until(loop.back_edge);
                                have i == 4u64 by { close(); }
                                have to_integer((10u32 + input[3] as uint32 - 65u32)) == hex_value(input[3]) by { close(); }
                                have to_integer(at(loop(0).head, h) + (10u32 + input[3] as uint32 - 65u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[3]) by { close(); }
                                have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) by { close(); }
                                have (i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3])) by { close(); }
                            }
                        }
                    }
                } else {
                    finish();
                    if 97 <= input[i] and input[i] <= 102 {
                        finish();
                        if i == 0u64 {
                            have at(loop(0).head, h) == 0u32 by { close(); }
                            have 97 <= input[0] and input[0] <= 102 by { close(); }
                            apply(lower_hex_digit(input[0]));
                            step_until(loop.back_edge);
                            have i == 1u64 by { close(); }
                            have to_integer((10u32 + input[0] as uint32 - 97u32)) == hex_value(input[0]) by { close(); }
                            have to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 97u32)) == 0 + hex_value(input[0]) by { close(); }
                            have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 97u32)) * 16 by { close(); }
                            have to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 97u32)) * 16 <= 4294967295 by { close(); }
                            have to_integer((at(loop(0).head, h) + (10u32 + input[0] as uint32 - 97u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[0] as uint32 - 97u32)) * 16 by { close(); }
                            have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                            have (i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0])) by { close(); }
                        } else {
                            finish();
                            if i == 1u64 {
                                have to_integer(h) == 16 * hex_value(input[0]) by { close(); }
                                apply(hex_value_range(input[0]));
                                have 97 <= input[1] and input[1] <= 102 by { close(); }
                                apply(lower_hex_digit(input[1]));
                                step_until(loop.back_edge);
                                have i == 2u64 by { close(); }
                                have to_integer((10u32 + input[1] as uint32 - 97u32)) == hex_value(input[1]) by { close(); }
                                have to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[1]) by { close(); }
                                have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) * 16 by { close(); }
                                have to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) * 16 <= 4294967295 by { close(); }
                                have to_integer((at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) * 16 by { close(); }
                                have h == (at(loop(0).head, h) + (10u32 + input[1] as uint32 - 97u32)) << 4u32 by { close(); }
                                have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                                have (i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1])) by { close(); }
                            } else {
                                finish();
                                if i == 2u64 {
                                    have to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) by { close(); }
                                    apply(hex_value_range(input[0]));
                                    apply(hex_value_range(input[1]));
                                    have 97 <= input[2] and input[2] <= 102 by { close(); }
                                    apply(lower_hex_digit(input[2]));
                                    step_until(loop.back_edge);
                                    have i == 3u64 by { close(); }
                                    have to_integer((10u32 + input[2] as uint32 - 97u32)) == hex_value(input[2]) by { close(); }
                                    have to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[2]) by { close(); }
                                    have 0 <= to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) * 16 by { close(); }
                                    have to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) * 16 <= 4294967295 by { close(); }
                                    have to_integer((at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) << 4u32) == to_integer(at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) * 16 by { close(); }
                                    have h == (at(loop(0).head, h) + (10u32 + input[2] as uint32 - 97u32)) << 4u32 by { close(); }
                                    have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                                    have (i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2])) by { close(); }
                                } else {
                                    finish();
                                    have i <= 3u64 by { close(); }
                                    have 1u64 <= i by { close(); }
                                    have 2u64 <= i by { close(); }
                                    have 3u64 <= i by { close(); }
                                    have i == 3u64 by { close(); }
                                    have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) by { close(); }
                                    apply(hex_value_range(input[0]));
                                    apply(hex_value_range(input[1]));
                                    apply(hex_value_range(input[2]));
                                    have 97 <= input[3] and input[3] <= 102 by { close(); }
                                    apply(lower_hex_digit(input[3]));
                                    step_until(loop.back_edge);
                                    have i == 4u64 by { close(); }
                                    have to_integer((10u32 + input[3] as uint32 - 97u32)) == hex_value(input[3]) by { close(); }
                                    have to_integer(at(loop(0).head, h) + (10u32 + input[3] as uint32 - 97u32)) == to_integer(at(loop(0).head, h)) + hex_value(input[3]) by { close(); }
                                    have to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) by { close(); }
                                    have (i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3])) by { close(); }
                                }
                            }
                        }
                    } else {
                        finish();
                        apply(not_hex_digit(input[i]));
                        have not (is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3])) by {
                            cases {
                                i == 0u64 and h == 0u32 => { have not is_hex(input[0]) by { close(); } close(); }
                                i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0]) => { have not is_hex(input[1]) by { close(); } close(); }
                                i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) => { have not is_hex(input[2]) by { close(); } close(); }
                                i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) => { have not is_hex(input[3]) by { close(); } close(); }
                                i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) => { have 4u64 <= i by { close(); } have false by { close(); } close(); }
                            }
                        }
                        if input[i] < 48 {
                            finish();
                        } else {
                            finish();
                            if input[i] < 65 {
                                finish();
                            } else {
                                finish();
                                if input[i] < 97 {
                                    finish();
                                } else {
                                    finish();
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    have (i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3])) by {
        cases {
            i == 0u64 and h == 0u32 => { have i < 4u64 by { close(); } have false by { close(); } close(); }
            i == 1u64 and is_hex(input[0]) and to_integer(h) == 16 * hex_value(input[0]) => { have i < 4u64 by { close(); } have false by { close(); } close(); }
            i == 2u64 and is_hex(input[0]) and is_hex(input[1]) and to_integer(h) == 256 * hex_value(input[0]) + 16 * hex_value(input[1]) => { have i < 4u64 by { close(); } have false by { close(); } close(); }
            i == 3u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) => { have i < 4u64 by { close(); } have false by { close(); } close(); }
            i == 4u64 and is_hex(input[0]) and is_hex(input[1]) and is_hex(input[2]) and is_hex(input[3]) and to_integer(h) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) => { close(); }
        }
    }
    step();
    have to_integer(result) == 4096 * hex_value(input[0]) + 256 * hex_value(input[1]) + 16 * hex_value(input[2]) + hex_value(input[3]) by { close(); }
}
