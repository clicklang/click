theorem t(x: int64) {
    requires x >= (5 : int64);
    requires x <= (265 : int64);
    requires to_integer(((x + 128 : int64) as int64)) <= 274;
    ensures to_integer(((x + 128) * (-2 : int64) : int64)) == to_integer((((x + 128 : int64) as int128) as uint32)) by {
        close();
    }
}
