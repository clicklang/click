verifying "a.c";
extern void put(int *p) { consumes *p; ensures *p == 2; }
extern void get(int *p) { produces *p; ensures *p == 5; }
int32 f() { ensures result == 5; }
