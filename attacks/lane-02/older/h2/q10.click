theorem t(y: uint32) {
    requires y <= 2u32;
    ensures (y - 8u32) <= 2147483647u32 by { deduce(y <= 2u32); }
}
