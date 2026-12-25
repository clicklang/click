verifying "t.c";
struct h mk(int32 *p) { ensures result.p == p; }
int32 f() { ensures result == 1; }
