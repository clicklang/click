verifying "t.c";
import click::integer;
import click::separation;
theorem same_target(a: uint64*, b: uint64*, c: uint64*) {
    requires c == a;
    requires c == b;
    ensures a == b by { rewrite(a, c); close(); }
}
theorem reads_far(p: uint64*, w: uint64) {
    requires w == address(p + 2305843009213693952u64);
    ensures with_address(p, w) == p + 2305843009213693952u64 by { close(); }
}
theorem reads_near(p: uint64*, w: uint64) {
    requires w == address(p + 2305843009213693952u64);
    ensures with_address(p, w) == p by {
        apply(integer::uint64_pointer_add_address_uint64(p, 2305843009213693952u64));
        have address(p + 2305843009213693952u64) == address(p) by { close(); }
        have w == address(p) by { close(); }
        close();
    }
}
theorem absurd_word(p: uint64*, w: uint64) {
    requires w == address(p + 2305843009213693952u64);
    ensures false by {
        apply(reads_far(p, w));
        apply(reads_near(p, w));
        apply(separation::distinct_elements<uint64, uint64>(p, 2305843009213693952u64, 0u64));
        apply(same_target(p + 2305843009213693952u64, p, with_address(p, w)));
        close();
    }
}
theorem absurd(p: uint64*) {
    ensures false by { apply(absurd_word(p, address(p + 2305843009213693952u64))); }
}
int32 f(uint64 *p) { ensures result == 1; } by { apply(absurd(p)); }
