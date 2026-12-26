verifying "t.c";
resource by(o: uint8*, n: uint64) { owns o[0..n]; }
void f(uint8* o, uint8* s, uint64 n) { consumes uninitialized(o[0..n]); owns uninitialized(s[0..n]); requires 1 <= n; requires n <= 100; produces by(o, n); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, n)); close(); }
