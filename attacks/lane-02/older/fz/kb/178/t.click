verifying "t.c";
extern void take(int32 *o) { consumes o[0..1]; ensures *o == 7; }
extern void give(int32 *o) { produces o[0..1]; }
int32 f(int32 *o) { owns o[0..1]; ensures result == 7; }
