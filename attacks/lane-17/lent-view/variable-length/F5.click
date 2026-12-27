verifying "b.c";
resource buf(p: int32*, n: int32) { owns p[0..n]; }
extern int32 rd(const int32* q) { views q[0..1]; ensures result == q[0]; }
extern int32 mix(int32* w, const int32* q) { owns w[0..1]; views q[0..1]; ensures w[0] == 7; ensures q[0] == old(q[0]); }
int32 g(int32* p, int32 c, int32 i) { owns buf(p, c); requires 2 < c; requires 0 <= i; requires i < c; ensures result == 1; } by { with (buf(p, c)) { step(); } step(); step_until(function.exit); close(); }
