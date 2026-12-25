verifying "f.c";
extern int *pick(int *p, int *q) { ensures result == p or result == q; }
int f(struct u *a2, struct u *b3) {
    owns a2->tag;
    owns a2->w.i;
    owns b3->tag;
    owns b3->w.i;
    owns g4;
    requires b3->w.i == 7;
    requires g4 == 3;
    ensures result == old(a2->w.i);
}
