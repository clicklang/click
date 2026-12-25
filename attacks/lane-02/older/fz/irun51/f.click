verifying "f.c";
extern void take2(int *a) { consumes *a; ensures *a == 2; }
extern void give(int *a) { produces *a; }
int f(int *o1) {
    owns *o1;
    owns g2;
    requires *o1 == 2;
    ensures 0 == 0;
}
