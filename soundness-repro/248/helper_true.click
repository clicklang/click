verifying "helper.c";
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void set2(int *a) { owns *a; ensures *a == 2; }
extern void set5(int *a) { owns *a; ensures *a == 5; }
int f() { ensures result == 5; }
