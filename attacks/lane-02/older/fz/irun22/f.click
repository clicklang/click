verifying "f.c";
extern void cpo(int *a, int *b) { owns *a; owns *b; ensures *a == old(*b); }
extern int *mk() { allocates(result, 4); produces *result; }
extern int *idp(int *p) { ensures result == p; }
extern int *zero() { allocates(result, 4); produces *result; ensures *result == 0; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(struct u *a1, struct u *b2) {
    owns a1->tag;
    owns a1->w.i;
    owns b2->tag;
    owns b2->w.i;
    requires b2->w.i == 7;
    requires b2->tag == 1;
    ensures result == old(b2->tag);
}
