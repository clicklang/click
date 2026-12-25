theorem t(x: int64, y: int32, z: uint8) {
    requires 0i64 <= x;
    requires x <= 2i64;
    requires 2 <= y;
    requires y <= 3;
    requires 0 <= to_integer(z);
    requires to_integer(z) <= 4;
    ensures to_integer((y as int64)) != 3 by {
        deduce(0i64 <= x, x <= 2i64, 2 <= y, y <= 3, 0 <= to_integer(z), to_integer(z) <= 4);
    }
}
