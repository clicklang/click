verifying "a.c";
int32 spin(int32 n) { ensures n != 3; } by { if n == 3 { loop { invariant n == 3; } } else { loop { decreases n; invariant n != 3; } } }
int32 top() { ensures 0 == 1; }
