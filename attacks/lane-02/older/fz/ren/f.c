struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g3;
int f(int *o2) {
    { int zzg3 = 2; *o2 = zzg3; }
    int y4 = g3 | g3;
    int res = y4;
    return res;
}
