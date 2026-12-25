verifying "t.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, uint64 i) { requires i == 0; consumes uninitialized(p[0..1]); produces arr(p, 1); ensures 0 == 0; } by { step_until(function.exit); have defined(p[i]) by { close(); } have &p[0] == &p[i] by { rewrite(i, 0); close(); } have defined(p[0]) by { close(); } fold(arr(p, 1)); close(); }
