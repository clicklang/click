verifying "f.c";
extern struct bx *mkba(int *p) { allocates(result, 16); produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern void dropb(struct bx *p) { consumes *p; }
extern void freeb(struct bx *p) { consumes allocation(p, 16); consumes *p; }
extern void seth(struct h *a, int *v) { owns *a; ensures a->p == v; ensures a->t == old(a->t); }
int f(int *o1, int i2, int *o3) {
    owns o1[0..2];
    owns *o3;
    owns g4;
    requires o1[1] == 5;
    requires 0 <= i2 and i2 < 2;
    requires g4 == 1;
    ensures result == old(o1[0]);
}
