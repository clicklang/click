verifying "f.c";
extern int *zero() { allocates(result, 4); produces *result; ensures *result == 0; }
extern void take7(int *a) { consumes *a; ensures *a == 7; }
extern void give(int *a) { produces *a; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o1) {
    owns *o1;
    owns g2;
    ensures result == 0;
}
