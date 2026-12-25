verifying "f.c";
extern struct bx *mkba2(int *p) { allocates(result, 16); produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->v == 2; }
extern void dropb(struct bx *p) { consumes *p; }
extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }
extern int *anyk2() { produces *result; ensures *result == 2; }
extern void drop(int *a) { consumes *a; }
int f(int *o1) {
    owns o1[0..3];
    ensures result == 5;
}
