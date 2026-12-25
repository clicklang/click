theorem t(y: uint64) {
    requires y <= 2u64;
    ensures (y - 8u64) <= 18446744073709551609u64 by { deduce(y <= 2u64); }
}
