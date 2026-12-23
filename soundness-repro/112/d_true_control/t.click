verifying "t.c";
struct s g() { ensures result.x == 1; }
int32 f(int32 k) { requires 0 <= k and k < 2; ensures result == 1; }
