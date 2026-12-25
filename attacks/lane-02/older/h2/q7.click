theorem t(y: uint64) {
    requires y <= 2u64;
    ensures (y - 8u64) <= 100u64 by { deduce(y <= 2u64); }
}
