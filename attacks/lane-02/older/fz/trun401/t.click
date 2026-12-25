theorem t(x: uint64, y: uint64) {
    requires 5u64 <= x;
    requires x <= 17u64;
    requires 0u64 <= y;
    requires y <= 6u64;
    requires to_integer(y << 3u64) < 48;
    requires to_integer(((y as int32) as uint16) as uint64) < 4;
    ensures to_integer((y << 3u64) - 255u64) <= 18446744073709551384 by {
        deduce(5u64 <= x, x <= 17u64, 0u64 <= y, y <= 6u64, to_integer(y << 3u64) < 48, to_integer(((y as int32) as uint16) as uint64) < 4);
    }
}
