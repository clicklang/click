verifying "z.c";
extern int *mk() { allocates(result, 4); produces *result; }
extern int *any() { produces *result; }
extern void touch(int *a) { owns *a; ensures *a == 2; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
extern void drop(int *a) { consumes *a; }
int t() { ensures result == 5; }
