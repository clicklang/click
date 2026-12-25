verifying "f.c";
extern int *mk() { allocates(result, 4); produces *result; }
extern int *any() { produces *result; }
extern int *idp(int *p) { ensures result == p; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
extern void drop(int *a) { consumes *a; }
int f(int *o1, int i2, int i3) {
    owns o1[0..3];
    requires o1[2] == 5;
    requires 0 <= i2 and i2 < 3;
    requires 0 <= i3 and i3 < 3;
    ensures result <= 1;
}
