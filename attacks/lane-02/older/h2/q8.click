theorem t(y: uint32) {
    requires y <= 2u32;
    ensures (y + 4294967288u32) <= 4294967289u32 by { deduce(y <= 2u32); }
}
