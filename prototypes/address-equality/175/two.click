verifying "two.c";
extern int32 *make(int32 n) { allocates(result, 4); produces result[0..1]; ensures result != 0; ensures *result == n; }
extern void drop(int32 *p) { consumes allocation(p, 4); consumes p[0..1]; }
int32 f() { ensures result == 0; }
