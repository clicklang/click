verifying "t.c";
abstract resource tok(q: int32*);
extern void take(int32* q) { consumes q[0..1]; produces tok(q); }
extern int32* back(int32* q) { consumes tok(q); ensures result == q; produces result[0..1]; }
int32 f() { ensures result == result; } by { step(); step(); step(); step(); have defined(x) by { close(); } step(); close(); }
