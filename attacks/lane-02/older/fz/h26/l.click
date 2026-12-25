verifying "l.c";
extern void s2(int *a) { owns *a; ensures *a == 2; }
extern void s7(int *a) { owns *a; ensures *a == 7; }
extern void st(int *a) { owns *a; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->v == 3; }
extern struct bx *nw() { produces *result; ensures aligned(result, 8); }
int f(int *o) { owns *o; ensures result == 2; } by { step(); step(); step(); step(); step(); step(); have *(&x) == 2; step_until(function.exit); close(); }