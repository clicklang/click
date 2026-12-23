verifying "a.c";
abstract resource parked(p: int32*);
extern void park(int32* p) { consumes p[0..1]; produces parked(p); ensures p[0] == old(p[0]); }
extern void unpark(int32* p) { consumes parked(p); produces p[0..1]; ensures p[0] == 7; }
int32 top(int32* p) { owns p[0..1]; ensures 1 == 2; }
