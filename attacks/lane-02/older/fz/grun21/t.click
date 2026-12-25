theorem t(x: int32) {
    requires x >= (5 : int32);
    requires x <= (135 : int32);
    requires to_integer(((x as int16) & 200 : int16)) > 8;
    ensures ((x as int16) & 200 : int16) <= (127 : int16) by {
        deduce();
    }
}
