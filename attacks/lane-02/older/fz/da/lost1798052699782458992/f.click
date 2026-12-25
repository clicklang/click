verifying "f.c";
extern void take7(int *a) { consumes *a; ensures *a == 7; }
extern void give5(int *a) { produces *a; ensures *a == 5; }
extern void seth(struct h *a, int *v) { owns *a; ensures a->p == v; ensures a->t == old(a->t); }
int f(int *o2, struct u *a3, struct u *b4) {
    owns *o2;
    owns a3->tag;
    owns a3->w.i;
    owns b4->tag;
    owns b4->w.i;
    owns g5;
    requires b4->w.i == 7;
    ensures result == old(a3->tag);
}
