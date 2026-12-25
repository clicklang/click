struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *mk(void);
void touch(int *a);
void fi(int *a);
int f(int *o2) {
    int x1 = 7;
    int *b3 = mk();
    *b3 = 7;
    x1 = 1;
    *b3 = 7;
    touch(b3);
    int *b4 = mk();
    int res = x1;
    fi(b3);
    fi(b4);
    return res;
}
