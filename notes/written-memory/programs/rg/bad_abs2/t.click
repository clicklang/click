verifying "t.c";
abstract resource tok(q: int32*);
extern void take(int32* q) { consumes q[0..1]; produces tok(q); }
extern void back(int32* q) { consumes tok(q); produces uninitialized(q[0..1]); }
int32 f(int32* p, int32* z) { requires z == p; owns uninitialized(*p); ensures result == result; }
