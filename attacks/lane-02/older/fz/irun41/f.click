verifying "f.c";
extern int *mk() { allocates(result, 4); produces *result; }
contract void C2(int32* a) { owns *a; ensures *a == 2; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o2, void (*cb2)(int32*)) {
    owns *o2;
    requires C2(cb2);
    ensures result == old(*o2);
}
