struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int look(int *a);
int *idp(int *p);
int *anyk1(void);
void drop(int *a);
int f(int *o1, int i3) {
    int x2[4] = {2, 1, 7, 3};
    int r4 = look(&x2[2]);
    x2[2] = 7;
    int *i5 = idp(&o1[2]);
    int *b6 = anyk1();
    int res = *i5;
    drop(b6);
    return res;
}
