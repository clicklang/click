struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
struct bx *mkba2(int *p);
void dropb(struct bx *p);
void freeb(struct bx *p);
int *anyk2(void);
void drop(int *a);
int f(int *o1) {
    struct bx *d2 = mkba2(&o1[1]);
    *d2->p = 5;
    int *b3 = anyk2();
    int res = o1[1];
    freeb(d2);
    drop(b3);
    return res;
}
