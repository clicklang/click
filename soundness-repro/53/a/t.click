verifying "t.c";
int32 one(int32 x) { ensures result == 1; }
int32 two(int32 x) { ensures result == 2; }
int32 f() { ensures result == 2; }
