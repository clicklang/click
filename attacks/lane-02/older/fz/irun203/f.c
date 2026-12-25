struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *mk(void);
int *any(void);
int *idp(int *p);
void fi(int *a);
void drop(int *a);
int f(int *o1, int i2, int i3) {
    int x4 = 7;
    *(&o1[1]) = 1;
    int *b5 = mk();
    *b5 = 1;
    int *b6 = any();
    int *i7 = idp(b5);
    int res = i2;
    fi(b5);
    drop(b6);
    return res;
}
