verifying "a.c";
extern void take(int32* o) { consumes o[0..1]; ensures *o == 7; }
extern int32* get() { produces result[0..1]; }
extern void put(int32* p) { consumes p[0..1]; }
void f2() { ensures true; }
void f(int32* o) { consumes o[0..1]; ensures *o == 7; }
