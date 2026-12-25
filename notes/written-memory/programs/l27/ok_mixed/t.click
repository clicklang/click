verifying "t.c";
int32 f(int32* p, uint64 n, uint64 c, uint64 i) { owns p[0..1]; owns uninitialized(p[1..c]); requires n <= c; requires c <= 1000; requires 1 < c; ensures result == result; } by { step_until(function.exit); close(); }
