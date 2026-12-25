verifying "f.c";
extern void cp(int *a, int *b) { owns *a; views *b; ensures *a == old(*b); }
extern struct bx *mkba2(int *p) { allocates(result, 16); produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->v == 2; }
extern void dropb(struct bx *p) { consumes *p; }
extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }
struct h mkh(int *p) { ensures result.p == p; }
extern int *anyk7() { produces *result; ensures *result == 7; }
extern void drop(int *a) { consumes *a; }
int f(int *o1, struct u *a2, struct u *b3) {
    owns *o1;
    owns *a2;
    owns b3->tag;
    owns b3->w.i;
    requires *o1 == 5;
    requires a2->w.i == 7;
    requires a2->tag == 7;
    requires b3->w.i == 5;
    ensures 0 == 0;
}
