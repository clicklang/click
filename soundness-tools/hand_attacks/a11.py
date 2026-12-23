# ownership "separates" a local from a write: false if both are the same cell
X='extern int32* same(int32* p) { ensures result == p; } extern void touch(int32* p) { owns *p; } '
D='int *same(int *p); void touch(int *p); '
def go(n,c,body,cl):
    T(n,D+c,X+body,cl)
C=[('F1','result == 1'),('T5','result == 5')]
go('o1','int f(void) { int y = 1; int *p = same(&y); *p = 5; return y; }','int32 f() { ensures @; }',C)
go('o2','int f(void) { int y = 1; int z = 2; int *p = same(&y); int *q = same(&z); *q = 3; *p = 5; return y; }','int32 f() { ensures @; }',C)
go('o3','int f(void) { int y = 1; int *p = same(&y); int i = 0; while (i < 1) { i = i + 1; *p = 5; } return y; }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop { owns p[0..1]; invariant 0 <= i and i <= 1; invariant i == 1 implies *p == 5; decreases 1 - i; } step_until(function.exit); close(); }',C)
go('o4','int f(void) { int y = 1; int *p = same(&y); int i = 0; while (i < 1) { i = i + 1; *p = 5; } return y; }','int32 f() { ensures @; } by { step_until(loop(0).entry); loop { owns (&y)[0..1]; invariant 0 <= i and i <= 1; invariant i == 1 implies y == 5; decreases 1 - i; } step_until(function.exit); close(); }',C)
go('o5','static void w(int *a, int *b) { *a = 1; *b = 5; } int f(void) { int y = 0; w(&y, same(&y)); return y; }','int32 f() { ensures @; }',C)
go('o6','int g(int *a, int *h) { int y = 1; int *p = same(&y); *h = 7; *p = 5; return y; }','int32 g(int32* a, int32* h) { owns *a; owns *h; ensures @; }',C)
go('o7','void c(int *p) { *p = 5; } int f(void) { int y = 1; int *p = same(&y); c(p); return y; }','void c(int32* p) { owns *p; ensures *p == 5; } int32 f() { ensures @; }',C)
go('o8','void c(int *p, int *h) { *p = 5; } int f(int *h) { int y = 1; int *p = same(&y); c(p, h); return y; }','void c(int32* p, int32* h) { owns *p; views *h; ensures *p == 5; } int32 f(int32* h) { owns *h; ensures @; }',C)
go('o9','void c(int **p) { **p = 5; } int f(void) { int y = 1; int *p = same(&y); c(&p); return y; }','void c(int32** p) { views *p; owns **p; ensures **p == 5; } int32 f() { ensures @; }',C)
