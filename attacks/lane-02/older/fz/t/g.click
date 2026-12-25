verifying "f.c";
extern int **mk(int *p) { produces *result; ensures *result == p; }
extern void dropp(int **p) { consumes *p; }
int f(int *o) { owns *o; ensures result == 5; }
