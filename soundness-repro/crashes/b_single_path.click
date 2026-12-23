theorem t(a: uint8) { ensures to_integer((a as int64)) <= to_integer(((((a as int64) as int8) as uint64) as int64)); }
