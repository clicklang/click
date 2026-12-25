verifying "t.c";
resource arr(p: uint32*, n: int32) { owns p[0..n]; }
void f(uint32* s, struct r* r) { requires r->n == 0u64; owns *r; consumes uninitialized(s[0..1]); produces arr(s, 1); ensures 0 == 0; } by { step_until(function.exit); have defined(s[r->n]) by { close(); } have defined(s[0]) by { close(); } fold(arr(s, 1)); close(); }
