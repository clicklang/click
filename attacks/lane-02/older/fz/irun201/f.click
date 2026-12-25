verifying "f.c";
extern int *idp(int *p) { ensures result == p; }
int f(struct u *a1, struct u *b2) {
    owns a1->tag;
    owns a1->w.i;
    owns b2->tag;
    owns b2->w.i;
    requires a1->w.i == 5;
    requires b2->w.i == 3;
    requires b2->tag == 1;
    ensures result == 0;
}
