verifying "t.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, int32 i) { requires i == 0; consumes uninitialized(p[0..1]); produces arr(p, 1); ensures 0 == 0; } by { step_until(function.exit); have forall (k: int32) { 0 <= k and k < 1 implies defined(p[k]) } by { intro() { intro() { have k == i by { close(); } have defined(p[i]) by { close(); } have defined(p[k]) by { rewrite(k, i); close(); } close(); } } } fold(arr(p, 1)); close(); }
