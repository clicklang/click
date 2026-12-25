theorem t(x: uint64, y: uint64) {
    requires x >= (5 : uint64);
    requires x <= (19 : uint64);
    requires y >= (0 : uint64);
    requires y <= (6 : uint64);
    ensures to_integer((((y as int32) - 128) + 1 : int32)) == to_integer(((((y as int32) - 128) - (-100 : int32)) - 16 : int32)) by {
        deduce(x >= (5 : uint64), x <= (19 : uint64), y >= (0 : uint64), y <= (6 : uint64));
    }
}
