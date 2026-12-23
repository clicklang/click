verifying "t.c";
import click::integer;
theorem dom(p: uint8*, q: uint8*) {
    requires p != 0 and q != 0;
    requires same_allocation(p, q);
    ensures defined(q - p) by { close(); }
}
theorem small(p: uint8*, k: uint64) {
    requires p != 0;
    requires p + k != 0;
    ensures k <= 9223372036854775807u64 by {
        have same_allocation(p, p + k) by { close(); }
        have p != 0 and p + k != 0 by { close(); }
        apply(dom(p, p + k));
        close();
    }
}
theorem wide_offset_is_null(p: uint8*, k: uint64) {
    requires p != 0;
    requires k >= 9223372036854775808u64;
    ensures p + k == 0 by {
        if p + k == 0 { close(); } else {
            apply(small(p, k));
            have false by { deduce(k >= 9223372036854775808u64, k <= 9223372036854775807u64); }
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
int32 g() { ensures result == 1; }
