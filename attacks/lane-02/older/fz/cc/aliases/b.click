verifying "b.c" as cf;
extern void s7(int *a) { owns *a; ensures *a == 7; }
extern void s5(int *a) { owns *a; ensures *a == 5; }
extern int rd(int *a) { views *a; ensures result == *a; }
extern void any(int *a) { owns *a; }
extern void link(struct bx *b, int *p) { owns *b; ensures b->p == p; }
extern void setp(int **a, int *p) { owns *a; ensures *a == p; }
extern int *id(int *p) { ensures result == p; }
struct bx mkv(int *p) { ensures result.p == p; }
extern int **mk2(int *p) { produces *result; ensures aligned(result, 8); ensures *result == p; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void setg(int *p) { owns gp; ensures gp == p; }
extern void cpb(struct bx *a, struct bx *b) { owns *a; views *b; ensures a->p == old(b->p); }
int f() { owns cf::f::x; ensures result == 0; }
