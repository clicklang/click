verifying "t.c";
resource r(d: int32*, a: int32, b: int32, n: int32) { fact 0 <= a; fact a <= b; fact b <= n; fact n <= 100; owns d[0..a]; owns uninitialized(d[a..b]); owns d[b..n]; }
int32 f(int32* d, int32 a, int32 b, int32 n, int32 i) { requires b <= i; requires i < n; owns r(d, a, b, n); ensures 0 == 0; } by { unfold(r(d, a, b, n)); step_until(function.exit); fold(r(d, a, b, n)); close(); }
