verifying "f.c";
extern struct bx *mkb(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void dropb(struct bx *p) { consumes *p; }
extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }
extern void incg3() { owns g3; requires g3 < 1000; ensures g3 == old(g3) + 1; }
int f() {
    owns g3;
    requires g3 == 5;
    ensures 0 == 0;
}
