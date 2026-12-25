theorem t(x: int8, y: int64) {
    requires to_integer(x) >= 5;
    requires to_integer(x) <= 19;
    requires y >= (4611686018427387902 : int64);
    requires y <= (4611686018427387916 : int64);
    requires (x + 3 : int8) <= (9 : int8);
    ensures to_integer((((x + 3 : int8) as uint8) as int16)) != 8 by {
        deduce(to_integer(x) >= 5, to_integer(x) <= 19, y >= (4611686018427387902 : int64), y <= (4611686018427387916 : int64), (x + 3 : int8) <= (9 : int8));
    }
}
