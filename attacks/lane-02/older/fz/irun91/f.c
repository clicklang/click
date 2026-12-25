struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *mkk5(void);
void fill1(int *a, int n);
void touch(int *a);
void fi(int *a);
int f(int *o1, int i2, int *o4) {
    int x3 = 7;
    int *b5 = mkk5();
    fill1(o1, 2);
    int y6 = -o1[1 - i2];
    int i = 0; while (i < 2) { touch(o4); i = i + 1; }
    int res = x3;
    fi(b5);
    return res;
}
