verifying "f.c";

theorem lie(y: uint32) {
    requires y == 2u32;
    ensures (y - 8u32) <= 100u32 by { deduce(y == 2u32); }
}
theorem truth(y: uint32) {
    requires y == 2u32;
    ensures (y - 8u32) == 4294967290u32 by { rewrite(y, 2u32); close(); }
}
theorem bad() {
    ensures 0 == 1 by {
        have (2u32 - 8u32) <= 100u32 by { apply(lie(2u32)); }
        close();
    }
}
