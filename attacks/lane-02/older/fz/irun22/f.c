struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void cpo(int *a, int *b);
int *mk(void);
int *idp(int *p);
int *zero(void);
void fi(int *a);
int f(struct u *a1, struct u *b2) {
    cpo(&a1->w.i, &b2->tag);
    *(&a1->tag) = a1->tag;
    int *b3 = mk();
    int *i4 = idp(&a1->tag);
    int r5 = *(&b2->w.i);
    int *b6 = zero();
    int res = *b6;
    fi(b3);
    fi(b6);
    return res;
}
