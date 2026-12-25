verifying "f.c";
extern int *any() { produces *result; }
extern int look(int *a) { views *a; ensures result == *a; }
extern int *mkk1() { allocates(result, 4); produces *result; ensures *result == 1; }
extern void drop(int *a) { consumes *a; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o2) {
    owns *o2;
    requires *o2 == 5;
    ensures result == old(*o2);
}
