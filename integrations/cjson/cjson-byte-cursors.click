import click::integer;
import click::separation;

// If the span wrapped, a readable byte in it would have address zero.
theorem byte_span_bound(p: uint8*, n: uint64) {
    requires viewable(memory(p[0u64..n]));
    requires 0u64 < n;
    ensures to_integer(address(p)) + to_integer(n) <= 18446744073709551615 by {
        if 0u64 < address(p) {
            have 0u64 < address(p) by { close(); }
            apply(integer::uint64_subtract_to_integer(18446744073709551615u64, address(p)));
            have to_integer((18446744073709551615u64 - address(p))) + 1 <= 18446744073709551615 by { close(); }
            apply(integer::uint64_add_to_integer((18446744073709551615u64 - address(p)), 1u64));
            if ((18446744073709551615u64 - address(p)) + 1u64) <= n {
                apply(separation::viewable_offset_nonnull(p, 0u64, n, ((18446744073709551615u64 - address(p)) + 1u64)));
                apply(integer::uint8_pointer_add_address_uint64(p, ((18446744073709551615u64 - address(p)) + 1u64)));
                have ((address(p) + ((18446744073709551615u64 - address(p)) + 1u64) * 1u64) as uint64) == 0u64 by { close(); }
                have address(p + ((18446744073709551615u64 - address(p)) + 1u64)) == 0u64 by { close(); }
                close();
            } else { close(); }
        } else { close(); }
    }
}

theorem byte_offset_address(p: uint8*, k: uint64) {
    requires to_integer(address(p)) + to_integer(k) <= 18446744073709551615;
    ensures to_integer(address(p + k)) == to_integer(address(p)) + to_integer(k) by {
        apply(integer::uint8_pointer_add_address_uint64(p, k));
        have ((address(p) + k * 1u64) as uint64) == address(p) + k by { close(); }
        apply(integer::uint64_add_to_integer(address(p), k));
        have address(p + k) == address(p) + k by { close(); }
        close();
    }
}

theorem byte_cursor_exit(p: uint8*, i: uint64, stop: uint64, n: uint64) {
    requires viewable(memory(p[0u64..n]));
    requires i <= stop;
    requires stop < n;
    requires address(p + stop) <= address(p + i);
    ensures i == stop by {
        have 0u64 < n by { close(); }
        apply(byte_span_bound(p, n));
        have to_integer(address(p)) + to_integer(i) <= 18446744073709551615 by { close(); }
        have to_integer(address(p)) + to_integer(stop) <= 18446744073709551615 by { close(); }
        apply(byte_offset_address(p, i));
        apply(byte_offset_address(p, stop));
        have to_integer(address(p + stop)) <= to_integer(address(p + i)) by { close(); }
        have to_integer(stop) <= to_integer(i) by { close(); }
        have to_integer(i) == to_integer(stop) by { close(); }
        close();
    }
}

// Distance between two non-null cursors in the same byte buffer.
theorem remaining_bytes(p: uint8*, a: uint8*, b: uint8*, i: uint64, end: uint64) {
    requires a != 0 and b != 0;
    requires same_allocation(a, b);
    requires a == p + i and b == p + end;
    requires i < end and end <= 9223372036854775807u64;
    ensures to_integer(b - a) == to_integer(end) - to_integer(i) by {
        apply(integer::uint64_subtract_to_integer(end, i));
        apply(integer::uint64_add_to_integer(i, end - i));
        have i + (end - i) == end by { close(); }
        apply(integer::uint8_pointer_add_associate_uint64(p, i, end - i));
        have b == a + (end - i) by { close(); }
        apply(integer::uint8_pointer_distance_of_offset_uint64(a, b, end - i));
        close();
    }
}
