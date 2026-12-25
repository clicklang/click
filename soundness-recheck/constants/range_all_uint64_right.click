theorem right(n: uint64) {
    requires n == 3000000002u64;
    ensures (3000000000u64..n).all(|k| { 3000000000u64 <= k });
}
