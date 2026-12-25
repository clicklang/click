verifying "f.c";
extern void touch2(int *a) { owns *a; ensures *a == 2; }
extern struct bx *mkb3(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; ensures result->v == 3; }
extern void dropb(struct bx *p) { consumes *p; }
extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }
int f(int *o2) {
    owns *o2;
    ensures result == 2;
}
