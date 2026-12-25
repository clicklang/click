theorem t(y: uint32) {
    requires y <= 200u32;
    ensures (y - 8u32) <= 4294967289u32 by { deduce(y <= 200u32); }
}
