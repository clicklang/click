struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *any(void);
int look(int *a);
int *mkk1(void);
void drop(int *a);
void fi(int *a);
int f(int *o2) {
    int x1 = 3;
    int *b3 = any();
    int r4 = look(o2);
    int *b5 = mkk1();
    int res = *o2;
    drop(b3);
    fi(b5);
    return res;
}
