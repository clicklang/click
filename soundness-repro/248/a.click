verifying "a.c";
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void set7(int *a) { owns *a; ensures *a == 7; }
extern void set5(int *a) { owns *a; ensures *a == 5; }
int f() { ensures result == 7; }
