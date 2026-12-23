verifying "a.c";
extern int32* mk(int32 n) { requires n >= 0; allocates(result, n); }
extern void drop(int32* p, int32 n) { consumes allocation(p, n); }
int32 top(int32 n) { requires n >= 0; ensures result == 0; }
