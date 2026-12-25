verifying "b.c";
extern void s7(int *a) { owns *a; ensures *a == 7; }
extern void s5(int *a) { owns *a; ensures *a == 5; }
extern void setp(int **a, int *p) { owns *a; ensures *a == p; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void w5(int *a, int i) { owns a[i]; ensures a[i] == 5; }
extern void z(int *a, int n) { requires 0 <= n; owns a[0..n]; ensures forall (k: int32) { 0 <= k and k < n implies a[k] == 5 }; }
extern void b5(unsigned char *a) { owns a[0..4]; ensures a[0] == 5u8; ensures a[1] == 0u8; ensures a[2] == 0u8; ensures a[3] == 0u8; }
extern void c5(int **a) { views *a; owns **a; ensures **a == 5; }
extern int *pick(int *a, int *b) { ensures result == a or result == b; ensures result == b; }
extern void two(int *a, int *b) { owns *a; owns *b; ensures *a == 5; ensures *b == 6; }
int f(int n) { requires n == 1; ensures result == 9; }