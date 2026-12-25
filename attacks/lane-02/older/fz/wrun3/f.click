verifying "f.c";
int16 f0(int32 p0) { requires 256 <= to_integer(p0) and to_integer(p0) <= 257; ensures to_integer(result) != 6; }
