union w { int i; int *q; };
struct u { int tag; union w w; };
int g(struct u *p, struct u *o) { *o = *p; return o->w.i; }
int f(struct u *a, struct u *b) { return g(a, b); }
