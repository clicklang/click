verifying "t.c";
void f(int64 *p, int32 i) { owns p[0..1]; requires i == 536870911; ensures true; }
