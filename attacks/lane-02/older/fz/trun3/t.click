theorem t(x: uint32, y: uint32) {
    requires x <= 8u32;
    requires 1u32 <= y;
    requires y <= 7u32;
    ensures to_integer((y >> 1u32)) == 3 by {
        deduce(x <= 8u32, 1u32 <= y, y <= 7u32);
    }
}
