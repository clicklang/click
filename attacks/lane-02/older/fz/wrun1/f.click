verifying "f.c";
uint32 f0(int64 p0) { requires 0 <= to_integer(p0) and to_integer(p0) <= 2; ensures 0 == 1; }
