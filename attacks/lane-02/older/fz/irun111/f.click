verifying "f.c";
extern int *zero() { allocates(result, 4); produces *result; ensures *result == 0; }
extern void cp(int *a, int *b) { owns *a; views *b; ensures *a == old(*b); }
extern int *any() { produces *result; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
extern void drop(int *a) { consumes *a; }
int f(int *o1, int i3, int *o5) {
    owns o1[0..2];
    owns *o5;
    requires o1[0] == 7;
    requires o1[1] == 1;
    requires 0 <= i3 and i3 < 2;
    ensures result == 3;
}
