struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g5;
void take7(int *a);
void give5(int *a);
void seth(struct h *a, int *v);
int f(int *o2, struct u *a3, struct u *b4) {
    int x1 = 7;
    take7(&g5);
    give5(&g5);
    struct h h6; h6.p = &g5; h6.t = 1;
    struct h h7; h7.p = o2; h7.t = 1;
    seth(&h7, &b4->tag);
    int res = b4->tag;
    return res;
}
