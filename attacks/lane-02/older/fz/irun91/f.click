verifying "f.c";
extern int *mkk5() { allocates(result, 4); produces *result; ensures *result == 5; }
extern void fill1(int *a, int n) { requires n >= 0; owns a[0..n]; ensures forall (j: int32) { 0 <= j and j < n implies a[j] == 1 }; }
extern void touch(int *a) { owns *a; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
int f(int *o1, int i2, int *o4) {
    owns o1[0..2];
    owns *o4;
    requires o1[0] == 7;
    requires o1[1] == 3;
    requires 0 <= i2 and i2 < 2;
    requires *o4 == 1;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
    }
}
