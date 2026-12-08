// Arithmetic ceilings for the unchanged adler2 deferred-reduction loop.
// These prove bounds on proposed lane invariants and their next additions.
// Establishing and preserving those invariants over the actual iterators is
// a separate obligation; no computed checksum result is assumed here.

function adler_lane_triangle(n: Integer) -> Integer {
    truncating_quotient(n * (n + 1), 2)
}

function adler_lane_a_ceiling(n: Integer) -> Integer { 65520 + 255 * n }
function adler_lane_b_ceiling(n: Integer) -> Integer {
    65520 + 65520 * n + 255 * adler_lane_triangle(n)
}

theorem adler_lane_half_product_5551(n: Integer, divisor: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    requires 2 <= divisor;
    requires divisor <= 2;
    requires divisor != 0;
    ensures truncating_quotient(n * (n + 1), divisor) <= 15409576 by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5552 by deduce(n <= 5551);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        have n * (n + 1) <= 30819152 by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        deduce(0 <= n * (n + 1), n * (n + 1) <= 30819152, 2 <= divisor, divisor <= 2);
    }
}

theorem adler_lane_triangle_5551(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_triangle(n) <= 15409576 by {
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        apply(adler_lane_half_product_5551(n, 2));
    }
}

theorem adler_lane_ceiling_5551(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_a_ceiling(n) <= 1481025 by {
        reveal(adler_lane_a_ceiling(n));
        rewrite(adler_lane_a_ceiling(n), ((65520 + (255 * to_integer(n))) : Integer));
        deduce(n <= 5551);
    }
    ensures adler_lane_b_ceiling(n) <= 4293208920 by {
        have adler_lane_triangle(n) <= 15409576 by apply(adler_lane_triangle_5551(n));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        deduce(n <= 5551, adler_lane_triangle(n) <= 15409576);
    }
}

theorem adler_lane_half_product_5552(n: Integer, divisor: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    requires 2 <= divisor;
    requires divisor <= 2;
    requires divisor != 0;
    ensures truncating_quotient(n * (n + 1), divisor) <= 15415128 by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5553 by deduce(n <= 5552);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5552, 1 <= n + 1, n + 1 <= 5553);
        }
        have n * (n + 1) <= 30830256 by {
            deduce(0 <= n, n <= 5552, 1 <= n + 1, n + 1 <= 5553);
        }
        deduce(0 <= n * (n + 1), n * (n + 1) <= 30830256, 2 <= divisor, divisor <= 2);
    }
}

theorem adler_lane_triangle_5552(n: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    ensures adler_lane_triangle(n) <= 15415128 by {
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        apply(adler_lane_half_product_5552(n, 2));
    }
}

theorem adler_lane_ceiling_5552(n: Integer) {
    requires 0 <= n;
    requires n <= 5552;
    ensures adler_lane_a_ceiling(n) <= 1481280 by {
        reveal(adler_lane_a_ceiling(n));
        rewrite(adler_lane_a_ceiling(n), ((65520 + (255 * to_integer(n))) : Integer));
        deduce(n <= 5552);
    }
    ensures adler_lane_b_ceiling(n) <= 4294690200 by {
        have adler_lane_triangle(n) <= 15415128 by apply(adler_lane_triangle_5552(n));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        deduce(n <= 5552, adler_lane_triangle(n) <= 15415128);
    }
}

theorem adler_lane_initial_ceiling() {
    ensures adler_lane_a_ceiling(0) == 65520 by {
        reveal(adler_lane_a_ceiling(0));
        rewrite(adler_lane_a_ceiling(0), ((65520 + (255 * to_integer(0))) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(0) == 65520 by {
        reveal(adler_lane_b_ceiling(0));
        rewrite(adler_lane_b_ceiling(0), ((65520 + (65520 * to_integer(0)) + (255 * adler_lane_triangle(0))) : Integer));
        reveal(adler_lane_triangle(0));
        rewrite(adler_lane_triangle(0), (truncating_quotient((to_integer(0) * (to_integer(0) + 1)), 2) : Integer)); close();
    }
}

theorem adler_lane_step_a(n: Integer, a: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= a;
    requires a <= adler_lane_a_ceiling(n);
    requires 0 <= byte;
    requires byte <= 255;
    ensures 0 <= a + byte by deduce(0 <= a, 0 <= byte);
    ensures a + byte <= 1481280 by {
        have n <= 5551 by deduce(n < 5552);
        have adler_lane_a_ceiling(n) <= 1481025 by apply(adler_lane_ceiling_5551(n));
        deduce(a <= adler_lane_a_ceiling(n), adler_lane_a_ceiling(n) <= 1481025, byte <= 255);
    }
}

theorem adler_lane_step_b(n: Integer, a: Integer, b: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= a;
    requires a <= adler_lane_a_ceiling(n);
    requires 0 <= b;
    requires b <= adler_lane_b_ceiling(n);
    requires 0 <= byte;
    requires byte <= 255;
    ensures 0 <= b + (a + byte) by { deduce(0 <= b, 0 <= a, 0 <= byte); }
    ensures b + (a + byte) <= 4294690200 by {
        have n <= 5551 by deduce(n < 5552);
        have adler_lane_b_ceiling(n) <= 4293208920 by apply(adler_lane_ceiling_5551(n));
        have a + byte <= 1481280 by apply(adler_lane_step_a(n, a, byte));
        deduce(b <= adler_lane_b_ceiling(n), adler_lane_b_ceiling(n) <= 4293208920, a + byte <= 1481280);
    }
}

theorem adler_lane_limit_is_tight() {
    ensures adler_lane_b_ceiling(5552) == 4294690200 by {
        reveal(adler_lane_b_ceiling(5552));
        rewrite(adler_lane_b_ceiling(5552), ((65520 + (65520 * to_integer(5552)) + (255 * adler_lane_triangle(5552))) : Integer)); reveal(adler_lane_triangle(5552)); rewrite(adler_lane_triangle(5552), (truncating_quotient((to_integer(5552) * (to_integer(5552) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5552) <= 4294967295 by {
        reveal(adler_lane_b_ceiling(5552));
        rewrite(adler_lane_b_ceiling(5552), ((65520 + (65520 * to_integer(5552)) + (255 * adler_lane_triangle(5552))) : Integer)); reveal(adler_lane_triangle(5552)); rewrite(adler_lane_triangle(5552), (truncating_quotient((to_integer(5552) * (to_integer(5552) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5553) == 4296171735 by {
        reveal(adler_lane_b_ceiling(5553));
        rewrite(adler_lane_b_ceiling(5553), ((65520 + (65520 * to_integer(5553)) + (255 * adler_lane_triangle(5553))) : Integer)); reveal(adler_lane_triangle(5553)); rewrite(adler_lane_triangle(5553), (truncating_quotient((to_integer(5553) * (to_integer(5553) + 1)), 2) : Integer)); close();
    }
    ensures adler_lane_b_ceiling(5553) > 4294967295 by {
        reveal(adler_lane_b_ceiling(5553));
        rewrite(adler_lane_b_ceiling(5553), ((65520 + (65520 * to_integer(5553)) + (255 * adler_lane_triangle(5553))) : Integer)); reveal(adler_lane_triangle(5553)); rewrite(adler_lane_triangle(5553), (truncating_quotient((to_integer(5553) * (to_integer(5553) + 1)), 2) : Integer)); close();
    }
}
theorem adler_lane_a_invariant_step(n: Integer, a: Integer, byte: Integer) {
    requires a <= adler_lane_a_ceiling(n);
    requires byte <= 255;
    ensures a + byte <= adler_lane_a_ceiling(n + 1) by {
        reveal(adler_lane_a_ceiling(n));
        have a <= 65520 + 255 * n by {
            rewrite(65520 + 255 * n, adler_lane_a_ceiling(n));
            close();
        }
        have a + byte <= (65520 + 255 * n) + 255 by {
            apply(click::integer::add_le(a, 65520 + 255 * n, byte, 255));
        }
        have 255 * (n + 1) == 255 * n + 255 * 1 by {
            apply(click::integer::multiply_add_left(n, 1, 255));
        }
        reveal(adler_lane_a_ceiling(n + 1));
        rewrite(adler_lane_a_ceiling(n + 1), ((65520 + (255 * to_integer((n + 1)))) : Integer));
        rewrite(255 * (n + 1), 255 * n + 255 * 1);
        deduce(a + byte <= (65520 + 255 * n) + 255);
    }
}

theorem adler_lane_triangle_successor(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_triangle(n + 1) == adler_lane_triangle(n) + (n + 1) by {
        have 1 <= n + 1 by deduce(0 <= n);
        have n + 1 <= 5552 by deduce(n <= 5551);
        have 0 <= n + 1 by deduce(0 <= n);
        have 0 <= n * (n + 1) by {
            deduce(0 <= n, n <= 5551, 1 <= n + 1, n + 1 <= 5552);
        }
        have (n + 1) * ((n + 1) + 1) == n * (n + 1) + 2 * (n + 1) by {
            deduce();
        }
        reveal(adler_lane_triangle(n + 1));
        rewrite(adler_lane_triangle(n + 1), (truncating_quotient((to_integer((n + 1)) * (to_integer((n + 1)) + 1)), 2) : Integer));
        reveal(adler_lane_triangle(n));
        rewrite(adler_lane_triangle(n), (truncating_quotient((to_integer(n) * (to_integer(n) + 1)), 2) : Integer));
        rewrite((n + 1) * ((n + 1) + 1), n * (n + 1) + 2 * (n + 1));
        deduce(0 <= n * (n + 1), 0 <= n + 1);
    }
}

theorem adler_lane_b_ceiling_successor(n: Integer) {
    requires 0 <= n;
    requires n <= 5551;
    ensures adler_lane_b_ceiling(n + 1) == adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1) by {
        have adler_lane_triangle(n + 1) == adler_lane_triangle(n) + (n + 1) by apply(adler_lane_triangle_successor(n));
        reveal(adler_lane_b_ceiling(n + 1));
        rewrite(adler_lane_b_ceiling(n + 1), ((65520 + (65520 * to_integer((n + 1))) + (255 * adler_lane_triangle((n + 1)))) : Integer));
        reveal(adler_lane_b_ceiling(n));
        rewrite(adler_lane_b_ceiling(n), ((65520 + (65520 * to_integer(n)) + (255 * adler_lane_triangle(n))) : Integer));
        reveal(adler_lane_a_ceiling(n + 1));
        rewrite(adler_lane_a_ceiling(n + 1), ((65520 + (255 * to_integer((n + 1)))) : Integer));
        have 65520 * (n + 1) == 65520 * n + 65520 * 1 by {
            apply(click::integer::multiply_add_left(n, 1, 65520));
        }
        have 255 * (adler_lane_triangle(n) + (n + 1)) ==
            255 * adler_lane_triangle(n) + 255 * (n + 1) by {
            apply(click::integer::multiply_add_left(adler_lane_triangle(n), n + 1, 255));
        }
        rewrite(adler_lane_triangle(n + 1), adler_lane_triangle(n) + (n + 1));
        rewrite(65520 * (n + 1), 65520 * n + 65520 * 1);
        rewrite(255 * (adler_lane_triangle(n) + (n + 1)), 255 * adler_lane_triangle(n) + 255 * (n + 1));
        deduce();
    }
}

theorem adler_lane_b_invariant_step(n: Integer, a: Integer, b: Integer, byte: Integer) {
    requires 0 <= n;
    requires n < 5552;
    requires a <= adler_lane_a_ceiling(n);
    requires b <= adler_lane_b_ceiling(n);
    requires byte <= 255;
    ensures b + (a + byte) <= adler_lane_b_ceiling(n + 1) by {
        have n <= 5551 by deduce(n < 5552);
        have a + byte <= adler_lane_a_ceiling(n + 1) by apply(adler_lane_a_invariant_step(n, a, byte));
        have adler_lane_b_ceiling(n + 1) == adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1) by apply(adler_lane_b_ceiling_successor(n));
        rewrite(adler_lane_b_ceiling(n + 1), adler_lane_b_ceiling(n) + adler_lane_a_ceiling(n + 1));
        apply(click::integer::add_le(b, adler_lane_b_ceiling(n), a + byte, adler_lane_a_ceiling(n + 1)));
    }
}

// These implications now reach the actual widened guard in U32X4::add_assign.
theorem adler_lane_native_a_sum_fits(n: Integer, a: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a) + to_integer(byte) <= 4294967295 by {
        have to_integer(a) + to_integer(byte) <= 1481280 by apply(adler_lane_step_a(n, to_integer(a), to_integer(byte)));
        deduce(to_integer(a) + to_integer(byte) <= 1481280);
    }
}

theorem adler_lane_native_a_step(n: Integer, a: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((a as int64 + byte as int64)) <= to_integer(4294967295i64) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a as int64 + byte as int64) <= 4294967295;
        close();
    }
    ensures to_integer(a + byte) == to_integer(a) + to_integer(byte) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte);
        close();
    }
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(n + 1) by {
        have to_integer(a) + to_integer(byte) <= 4294967295 by apply(adler_lane_native_a_sum_fits(n, a, byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte);
        rewrite(to_integer(a + byte), to_integer(a) + to_integer(byte));
        apply(adler_lane_a_invariant_step(n, to_integer(a), to_integer(byte)));
    }
}

theorem adler_lane_native_b_sum_fits(n: Integer, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(b) + to_integer(a + byte) <= 4294967295 by {
        have to_integer(a + byte) == to_integer(a) + to_integer(byte) by apply(adler_lane_native_a_step(n, a, byte));
        have to_integer(b) + (to_integer(a) + to_integer(byte)) <= 4294690200 by apply(adler_lane_step_b(n, to_integer(a), to_integer(b), to_integer(byte)));
        deduce(
            to_integer(b) + (to_integer(a) + to_integer(byte)) <= 4294690200,
            to_integer(a + byte) == to_integer(a) + to_integer(byte)
        );
    }
}

theorem adler_lane_native_b_step(n: Integer, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= n;
    requires n < 5552;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(n);
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(n);
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((b as int64 + (a + byte) as int64)) <= to_integer(4294967295i64) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        have to_integer(b as int64 + (a + byte) as int64) <= 4294967295;
        close();
    }
    ensures to_integer(b + (a + byte)) == to_integer(b) + to_integer(a + byte) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        apply(click::integer::uint32_add_to_integer(b, a + byte));
        close();
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(n + 1) by {
        have to_integer(b) + to_integer(a + byte) <= 4294967295 by apply(adler_lane_native_b_sum_fits(n, a, b, byte));
        apply(click::integer::uint32_add_to_integer(b, a + byte));
        have to_integer(a + byte) == to_integer(a) + to_integer(byte) by apply(adler_lane_native_a_step(n, a, byte));
        rewrite(to_integer(b + (a + byte)), to_integer(b) + to_integer(a + byte));
        rewrite(to_integer(a + byte), to_integer(a) + to_integer(byte));
        apply(adler_lane_b_invariant_step(n, to_integer(a), to_integer(b), to_integer(byte)));
    }
}
