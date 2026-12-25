verifying "t.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, int32 i, int32 j) { requires i == 0; requires j == 1; consumes uninitialized(p[0..2]); produces arr(p, 2); ensures 0 == 0; } by { step_until(function.exit);  fold(arr(p, 2)); close(); }
