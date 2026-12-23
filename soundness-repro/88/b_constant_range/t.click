verifying "t.c";
int32 g(int64* q) { views q[0..268435456]; ensures q[1] == 9 implies result == 1; }
int32 f(void* p) { views (p as (int32*))[0..1]; ensures result == result; }
int32 run() { ensures result == result; }
