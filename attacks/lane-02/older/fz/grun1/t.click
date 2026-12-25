theorem t(x: int8) {
    requires to_integer(x) >= 5;
    requires to_integer(x) <= 127;
    ensures ((x + x : int8) as int64) >= (-128 : int64) by {
        deduce();
    }
}
