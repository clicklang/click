verifying "t.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, int32 j) { requires j == 1; owns p[0..1]; consumes uninitialized(p[1..2]); produces arr(p, 2); ensures 0 == 0; } by { step(); have defined(p[j]) by { close(); } have p + 1 == p + j by { rewrite(j, 1); close(); } have defined(p[1]) by { rewrite(p + 1, p + j); close(); } step_until(function.exit); fold(arr(p, 2)); close(); }
