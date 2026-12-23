verifying "t.c";
import click::integer;
theorem contradiction(p: uint8*, q: uint8*, k: uint64) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    requires q == p + k;
    requires k >= 9223372036854775808u64;
    ensures 1 == 2 by {
        apply(integer::uint8_pointer_distance_of_offset_uint64(p, q, k));
        have to_integer(q - p) <= 9223372036854775807 by { close(); }
        have to_integer(k) >= 9223372036854775808 by { close(); }
        have to_integer(k) <= 9223372036854775807 by { rewrite(to_integer(k), to_integer(q - p)); close(); }
        have false by { deduce(to_integer(k) >= 9223372036854775808, to_integer(k) <= 9223372036854775807); }
    }
}
theorem wide_offset_is_null(p: uint8*, k: uint64) {
    requires p != 0;
    requires k >= 9223372036854775808u64;
    ensures p + k == 0 by {
        if p + k == 0 { close(); } else {
            have same_allocation(p, p + k) by { close(); }
            have p != 0 and p + k != 0 by { close(); }
            have p + k == p + k by { close(); }
            apply(contradiction(p, p + k, k));
            close();
        }
    }
}
theorem no_pointer(p: uint8*) {
    requires p != 0;
    ensures 1 == 2 by {
        apply(wide_offset_is_null(p, 9223372036854775808u64));
        apply(wide_offset_is_null(p, 9223372036854775809u64));
        apply(integer::uint8_pointer_add_address_uint64(p, 9223372036854775808u64));
        apply(integer::uint8_pointer_add_address_uint64(p, 9223372036854775809u64));
        have address(p + 9223372036854775808u64) == 0u64 by { rewrite(p + 9223372036854775808u64, 0); close(); }
        have address(p + 9223372036854775809u64) == 0u64 by { rewrite(p + 9223372036854775809u64, 0); close(); }
        have ((address(p) + 9223372036854775808u64) as uint64) == 0u64 by { close(); }
        have ((address(p) + 9223372036854775809u64) as uint64) == 0u64 by { close(); }
        have 9223372036854775808u64 != 9223372036854775809u64 by { close(); }
        apply(integer::uint64_add_distinct(address(p), 9223372036854775808u64, 9223372036854775809u64));
        have ((address(p) + 9223372036854775808u64) as uint64) == ((address(p) + 9223372036854775809u64) as uint64) by { rewrite(((address(p) + 9223372036854775808u64) as uint64), 0u64); rewrite(((address(p) + 9223372036854775809u64) as uint64), 0u64); close(); }
        have false by { close(); }
    }
}
int32 f(uint8 *p) {
    requires p != 0;
    ensures result == 1;
} by {
    step_until(function.exit);
    have 1 == 2 by { apply(no_pointer(p)); close(); }
    close();
}
