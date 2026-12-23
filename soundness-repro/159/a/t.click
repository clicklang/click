verifying "t.c";
int32 g(int32 **pp, int32 *q) { owns pp[0..1]; owns q[0..1]; requires *pp == q; ensures result == 1; }
int32 top() { ensures result == 1; }
