theorem t(x: int64) {
    requires 5i64 <= x;
    requires x <= 6i64;
    ensures (to_integer((x - 31i64)) * 255) <= -6376 by {
        deduce(5i64 <= x, x <= 6i64);
    }
}
