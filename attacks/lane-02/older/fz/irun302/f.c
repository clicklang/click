struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g2;
int *zero(void);
void take7(int *a);
void give(int *a);
void fi(int *a);
int f(int *o1) {
    int *b3 = zero();
    int *v4 = g2 < 3 ? o1 : o1;
    take7(o1);
    int res = *b3;
    give(o1);
    fi(b3);
    return res;
}
