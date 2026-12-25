verifying "f.c";
extern int *mk() { allocates(result, 4); produces *result; }
extern void touch(int *a) { owns *a; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o2) {
    owns *o2;
    requires *o2 == 7;
    ensures result == old(*o2);
}
