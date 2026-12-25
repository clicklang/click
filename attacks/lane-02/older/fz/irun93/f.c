struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *anyk1(void);
int look(int *a);
void drop(int *a);
int f(int *o1, int i2) {
    int x3 = 5;
    int *b4 = anyk1();
    int y5 = o1[3 - i2] < 3 ? o1[3 - i2] : 3;
    int r6 = look(b4);
    if (y5 < 0) { *b4 = 1; }
    *(o1 + (3 - i2)) = x3;
    int res = y5;
    drop(b4);
    return res;
}
