verifying "a.c";
extern void mk(int32 **o, int32 *p) { produces o[0..1]; ensures *o == p; }
int32 f(int32 **o) { ensures result == 1; }
