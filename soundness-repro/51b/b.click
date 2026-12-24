import click::integer;
verifying "b.c";
theorem bound(u: int32*, v: int32*) {
    requires defined(u - v);
    ensures (((address(u) - address(v)) as uint64) as int64) / 4i64 == (u - v) by { close(); }
}
theorem words(w: uint64, x: uint64, y: uint64) {
    requires x == ((w + 8000000000000000000u64) as uint64);
    requires y == ((w - 8000000000000000000u64) as uint64);
    ensures ((x - y) as uint64) == 16000000000000000000u64 by { close(); }
}
theorem bad(p: int32*, a: int64, b: int64) {
    requires p != 0;
    requires a == 2000000000000000000i64;
    requires b == -2000000000000000000i64;
    ensures false by {
        have defined((p + a) - (p + b)) by { close(); }
        have ((p + a) - (p + b)) == 4000000000000000000i64 by { close(); }
        apply(bound(p + a, p + b));
        apply(integer::int32_pointer_add_address_int64(p, a));
        apply(integer::int32_pointer_add_address_int64(p, b));
        have address(p + a) == ((address(p) + 8000000000000000000u64) as uint64) by { close(); }
        have address(p + b) == ((address(p) - 8000000000000000000u64) as uint64) by { close(); }
        apply(words(address(p), address(p + a), address(p + b)));
        have ((address(p + a) - address(p + b)) as uint64) == 16000000000000000000u64 by { close(); }
        have (((address(p + a) - address(p + b)) as uint64) as int64) == -2446744073709551616i64 by { close(); }
        have (((address(p + a) - address(p + b)) as uint64) as int64) / 4i64 == -611686018427387904i64 by { close(); }
        close();
    }
}
int32 f(int32* p) {
    requires p != 0;
    ensures result == 0;
} by {
    apply(bad(p, 2000000000000000000i64, -2000000000000000000i64));
    step();
    close();
}
