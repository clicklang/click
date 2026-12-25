struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *any(void);
int *mkk5(void);
void drop(int *a);
void fi(int *a);
int f(int *o1, struct u *a2, struct u *b3, int *v4, int *v5) {
    int x6 = 3;
    *(&b3->tag) = 1;
    int *b7 = any();
    int *b8 = mkk5();
    int r9 = *(&x6);
    int y10 = r9 + b3->tag;
    int res = b3->tag;
    drop(b7);
    fi(b8);
    return res;
}
