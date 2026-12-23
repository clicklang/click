verifying "heap.c";
int32 same(int32 *p, int32 *q) { views q[0..1]; requires address(p) == address(q); ensures p[0] == q[0]; }
int32 put(int32 *q) { owns q[0..1]; ensures q[0] == 5; }
int32 f(int32 *old) { ensures result == 0; }
