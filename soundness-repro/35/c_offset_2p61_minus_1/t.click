import click::integer;
theorem reads_near(p: uint64*, w: uint64) {
    requires w == address(p + 2305843009213693951u64);
    ensures with_address(p, w) == p by {
        apply(integer::uint64_pointer_add_address_uint64(p, 2305843009213693951u64));
        have address(p + 2305843009213693951u64) == address(p) by { close(); }
        have w == address(p) by { close(); }
        close();
    }
}
