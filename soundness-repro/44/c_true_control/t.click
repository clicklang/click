verifying "t.c";
void f(int64 *p, int32 i) { owns p[0..1]; requires i == 0; ensures true; }
int32 g() { ensures result == 0; }
