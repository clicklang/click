theorem t(x: uint64, y: uint64) {
    requires 0u64 <= x;
    requires x <= 3u64;
    requires 2u64 <= y;
    ensures ((to_integer(x) - to_integer(((x as int64) as uint64))) - 5) <= -6 by {
        deduce(0u64 <= x, x <= 3u64, 2u64 <= y);
    }
}
