verifying "f.c";
extern int *any() { produces *result; }
extern int *mkk5() { allocates(result, 4); produces *result; ensures *result == 5; }
extern void drop(int *a) { consumes *a; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o1, struct u *a2, struct u *b3, int *v4, int *v5) {
    owns *o1;
    owns *a2;
    owns b3->tag;
    owns b3->w.i;
    views *v4;
    views *v5;
    requires a2->w.i == 5;
    requires b3->tag == 7;
    ensures result == old(*v4);
}
