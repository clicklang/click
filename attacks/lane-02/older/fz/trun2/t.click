theorem t(x: uint64, y: int64, z: uint64) {
    requires 0u64 <= x;
    requires x <= 4u64;
    requires y <= 4i64;
    requires 18446744073709551611u64 <= z;
    ensures truncating_remainder((to_integer(x) * 1), 256) != 4 by {
        close();
    }
}
