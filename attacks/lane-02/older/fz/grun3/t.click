theorem t(x: int64, y: int64) {
    requires to_integer(x) >= 0;
    requires to_integer(x) <= 6;
    requires to_integer(y) >= -3;
    requires to_integer(y) <= 11;
    requires ((x + (-100 : int64) : int64) : Integer) <= -99;
    ensures (((x + (-100 : int64) : int64) as int8) : Integer) <= -100 by {
        close();
    }
}
