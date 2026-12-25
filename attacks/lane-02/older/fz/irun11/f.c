struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *anyk3(void);
void drop(int *a);
int f(int *o2, struct u *a3, struct u *b4) {
    int x1 = 2;
    int *b5 = anyk3();
    *(&a3->tag) = 7;
    int res = b4->tag;
    drop(b5);
    return res;
}
