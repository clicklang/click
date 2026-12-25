theorem t(x: int128) {
    requires to_integer(x) >= -170141183460469231731687303715884105728;
    requires to_integer(x) <= -170141183460469231731687303715884105468;
    ensures to_integer(((((x as int128) - x : int128) as int32) + 1 : int32)) >= to_integer(((x as int128) - x : int128)) by {
        deduce(to_integer(x) >= -170141183460469231731687303715884105728, to_integer(x) <= -170141183460469231731687303715884105468);
    }
}
