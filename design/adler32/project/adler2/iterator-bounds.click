import "bounds.click";
import click::integer;

// The vector index is a logical observation of existing remaining-byte state.
// No runtime counter is added, and no loop invariant is assumed established.
function adler_lane_vectors_consumed(total: int32, remaining: int32) -> Integer {
    truncating_quotient(to_integer(total) - to_integer(remaining), 4)
}

theorem adler_lane_iterator_observations(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= to_integer(remaining);
    ensures to_integer(remaining) <= to_integer(total);
    ensures to_integer(total) <= 22208;
}

theorem adler_lane_iterator_consumed_bounds(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= to_integer(total) - to_integer(remaining) by {
        have to_integer(remaining) <= to_integer(total) by apply(adler_lane_iterator_observations(total, remaining));
        deduce(to_integer(remaining) <= to_integer(total));
    }
    ensures to_integer(total) - to_integer(remaining) <= 22208 by {
        have 0 <= to_integer(remaining) by apply(adler_lane_iterator_observations(total, remaining));
        have to_integer(total) <= 22208 by apply(adler_lane_iterator_observations(total, remaining));
        deduce(0 <= to_integer(remaining), to_integer(total) <= 22208);
    }
}

theorem adler_lane_iterator_count_bounds(consumed: Integer, divisor: Integer) {
    requires 0 <= consumed;
    requires consumed <= 22208;
    requires 4 <= divisor;
    requires divisor <= 4;
    requires divisor != 0;
    ensures 0 <= truncating_quotient(consumed, divisor) by {
        deduce(0 <= consumed, consumed <= 22208, 4 <= divisor, divisor <= 4);
    }
    ensures truncating_quotient(consumed, divisor) <= 5552 by {
        deduce(0 <= consumed, consumed <= 22208, 4 <= divisor, divisor <= 4);
    }
}

theorem adler_lane_iterator_index_bounds(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures 0 <= adler_lane_vectors_consumed(total, remaining) by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22208 by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_bounds(to_integer(total) - to_integer(remaining), 4));
    }
    ensures adler_lane_vectors_consumed(total, remaining) <= 5552 by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22208 by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_bounds(to_integer(total) - to_integer(remaining), 4));
    }
}

theorem adler_lane_iterator_initial(total: int32) {
    ensures adler_lane_vectors_consumed(total, total) == 0 by {
        have to_integer(total) - to_integer(total) == 0 by deduce();
        reveal(adler_lane_vectors_consumed(total, total));
        rewrite(adler_lane_vectors_consumed(total, total), (truncating_quotient((to_integer(total) - to_integer(total)), 4) : Integer));
        rewrite(to_integer(total) - to_integer(total), 0); close();
    }
}

theorem adler_lane_iterator_next_defined(total: int32, remaining: int32) {
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures defined(remaining - 4) by {
        have remaining <= 22208 by deduce(remaining <= total, total <= 22208);
        deduce(4 <= remaining, remaining <= 22208);
    }
}

theorem adler_lane_iterator_count_before_next(consumed: Integer, divisor: Integer) {
    requires 0 <= consumed;
    requires consumed <= 22204;
    requires 4 <= divisor;
    requires divisor <= 4;
    requires divisor != 0;
    ensures truncating_quotient(consumed, divisor) <= 5551 by {
        deduce(0 <= consumed, consumed <= 22204, 4 <= divisor, divisor <= 4);
    }
}

theorem adler_lane_iterator_index_before_next(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    ensures adler_lane_vectors_consumed(total, remaining) <= 5551 by {
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have 4 <= to_integer(remaining);
        have to_integer(total) <= 22208 by apply(adler_lane_iterator_observations(total, remaining));
        have to_integer(total) - to_integer(remaining) <= 22204 by deduce(4 <= to_integer(remaining), to_integer(total) <= 22208);
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        apply(adler_lane_iterator_count_before_next(to_integer(total) - to_integer(remaining), 4));
    }
}

theorem adler_lane_iterator_quotient_shift(consumed: Integer, increment: Integer) {
    requires 0 <= consumed;
    requires 0 <= increment;
    ensures truncating_quotient(consumed + 4 * increment, 4) == truncating_quotient(consumed, 4) + increment by {
        deduce(0 <= consumed, 0 <= increment);
    }
}

theorem adler_lane_iterator_successor(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires defined(remaining - 4);
    ensures adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by {
        have to_integer(remaining - 4) == to_integer(remaining) - 4;
        have 0 <= to_integer(total) - to_integer(remaining) by apply(adler_lane_iterator_consumed_bounds(total, remaining));
        have to_integer(total) - (to_integer(remaining) - 4) == (to_integer(total) - to_integer(remaining)) + 4 * 1 by deduce();
        reveal(adler_lane_vectors_consumed(total, remaining - 4));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), (truncating_quotient((to_integer(total) - to_integer(((remaining - 4) as int32))), 4) : Integer));
        reveal(adler_lane_vectors_consumed(total, remaining));
        rewrite(adler_lane_vectors_consumed(total, remaining), (truncating_quotient((to_integer(total) - to_integer(remaining)), 4) : Integer));
        rewrite(to_integer(remaining - 4), to_integer(remaining) - 4);
        rewrite(to_integer(total) - (to_integer(remaining) - 4), (to_integer(total) - to_integer(remaining)) + 4 * 1);
        apply(adler_lane_iterator_quotient_shift(to_integer(total) - to_integer(remaining), 1));
        deduce(
            truncating_quotient((to_integer(total) - to_integer(remaining)) + 4 * 1, 4)
                == truncating_quotient(to_integer(total) - to_integer(remaining), 4) + 1
        );
    }
}

// Compose the native lane updates with the index observed at the iterator head.
theorem adler_lane_iterator_native_step(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer((a as int64 + byte as int64)) <= to_integer(4294967295i64) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_step(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer((b as int64 + (a + byte) as int64)) <= to_integer(4294967295i64) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_step(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_step(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_step(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
}

theorem adler_lane_iterator_successor_ceilings(total: int32, remaining: int32) {
    requires 0 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires defined(remaining - 4);
    ensures adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by apply(adler_lane_iterator_successor(total, remaining));
        reveal(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), ((65520 + (255 * to_integer(adler_lane_vectors_consumed(total, (remaining - 4))))) : Integer));
        reveal(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1), ((65520 + (255 * to_integer((adler_lane_vectors_consumed(total, remaining) + 1)))) : Integer));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), adler_lane_vectors_consumed(total, remaining) + 1); close();
    }
    ensures adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by {
        have adler_lane_vectors_consumed(total, remaining - 4) == adler_lane_vectors_consumed(total, remaining) + 1 by apply(adler_lane_iterator_successor(total, remaining));
        reveal(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), ((65520 + (65520 * to_integer(adler_lane_vectors_consumed(total, (remaining - 4)))) + (255 * adler_lane_triangle(adler_lane_vectors_consumed(total, (remaining - 4))))) : Integer));
        reveal(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1), ((65520 + (65520 * to_integer((adler_lane_vectors_consumed(total, remaining) + 1))) + (255 * adler_lane_triangle((adler_lane_vectors_consumed(total, remaining) + 1)))) : Integer));
        reveal(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining - 4)));
        rewrite(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining - 4)), (truncating_quotient((to_integer(adler_lane_vectors_consumed(total, (remaining - 4))) * (to_integer(adler_lane_vectors_consumed(total, (remaining - 4))) + 1)), 2) : Integer));
        reveal(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining) + 1));
        rewrite(adler_lane_triangle(adler_lane_vectors_consumed(total, remaining) + 1), (truncating_quotient((to_integer((adler_lane_vectors_consumed(total, remaining) + 1)) * (to_integer((adler_lane_vectors_consumed(total, remaining) + 1)) + 1)), 2) : Integer));
        rewrite(adler_lane_vectors_consumed(total, remaining - 4), adler_lane_vectors_consumed(total, remaining) + 1); close();
    }
}

theorem adler_lane_iterator_native_preservation(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) by {
        have to_integer(a + byte) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_native_step(total, remaining, a, b, byte));
        have defined(remaining - 4) by apply(adler_lane_iterator_next_defined(total, remaining));
        have adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_successor_ceilings(total, remaining));
        rewrite(adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining) + 1)); close();
    }
    ensures to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) by {
        have to_integer(b + (a + byte)) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_native_step(total, remaining, a, b, byte));
        have defined(remaining - 4) by apply(adler_lane_iterator_next_defined(total, remaining));
        have adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)) == adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1) by apply(adler_lane_iterator_successor_ceilings(total, remaining));
        rewrite(adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining - 4)), adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining) + 1)); close();
    }
}

theorem adler_lane_iterator_boundaries() {
    ensures adler_lane_vectors_consumed(0, 0) == 0 by { reveal(adler_lane_vectors_consumed(0, 0)); rewrite(adler_lane_vectors_consumed(0, 0), (truncating_quotient((to_integer(0) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(3, 0) == 0 by { reveal(adler_lane_vectors_consumed(3, 0)); rewrite(adler_lane_vectors_consumed(3, 0), (truncating_quotient((to_integer(3) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(4, 0) == 1 by { reveal(adler_lane_vectors_consumed(4, 0)); rewrite(adler_lane_vectors_consumed(4, 0), (truncating_quotient((to_integer(4) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(8, 4) == 1 by { reveal(adler_lane_vectors_consumed(8, 4)); rewrite(adler_lane_vectors_consumed(8, 4), (truncating_quotient((to_integer(8) - to_integer(4)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22204, 0) == 5551 by { reveal(adler_lane_vectors_consumed(22204, 0)); rewrite(adler_lane_vectors_consumed(22204, 0), (truncating_quotient((to_integer(22204) - to_integer(0)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22208, 4) == 5551 by { reveal(adler_lane_vectors_consumed(22208, 4)); rewrite(adler_lane_vectors_consumed(22208, 4), (truncating_quotient((to_integer(22208) - to_integer(4)), 4) : Integer)); close(); }
    ensures adler_lane_vectors_consumed(22208, 0) == 5552 by { reveal(adler_lane_vectors_consumed(22208, 0)); rewrite(adler_lane_vectors_consumed(22208, 0), (truncating_quotient((to_integer(22208) - to_integer(0)), 4) : Integer)); close(); }
}

// Initialization after construction or MOD reduction uses only the real lengths.
theorem adler_lane_iterator_reduced_initial(total: int32, a: uint32, b: uint32) {
    requires to_integer(a) <= 65520;
    requires to_integer(b) <= 65520;
    ensures to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, total)) by {
        apply(adler_lane_iterator_initial(total));
        apply(adler_lane_initial_ceiling());
        rewrite(adler_lane_vectors_consumed(total, total), 0);
        rewrite(adler_lane_a_ceiling(0), 65520); close();
    }
    ensures to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, total)) by {
        apply(adler_lane_iterator_initial(total));
        apply(adler_lane_initial_ceiling());
        rewrite(adler_lane_vectors_consumed(total, total), 0);
        rewrite(adler_lane_b_ceiling(0), 65520); close();
    }
}

// Match both Integer-sum preconditions of the unchanged AddAssign helper.
theorem adler_lane_iterator_add_contracts(total: int32, remaining: int32, a: uint32, b: uint32, byte: uint32) {
    requires 0 <= remaining;
    requires 4 <= remaining;
    requires remaining <= total;
    requires total <= 22208;
    requires 0 <= to_integer(a);
    requires to_integer(a) <= adler_lane_a_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(b);
    requires to_integer(b) <= adler_lane_b_ceiling(adler_lane_vectors_consumed(total, remaining));
    requires 0 <= to_integer(byte);
    requires to_integer(byte) <= 255;
    ensures to_integer(a) + to_integer(byte) <= 4294967295 by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_a_sum_fits(adler_lane_vectors_consumed(total, remaining), a, byte));
    }
    ensures to_integer(b) + to_integer(a + byte) <= 4294967295 by {
        have 0 <= adler_lane_vectors_consumed(total, remaining) by apply(adler_lane_iterator_index_bounds(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) <= 5551 by apply(adler_lane_iterator_index_before_next(total, remaining));
        have adler_lane_vectors_consumed(total, remaining) < 5552 by deduce(adler_lane_vectors_consumed(total, remaining) <= 5551);
        apply(adler_lane_native_b_sum_fits(adler_lane_vectors_consumed(total, remaining), a, b, byte));
    }
}
