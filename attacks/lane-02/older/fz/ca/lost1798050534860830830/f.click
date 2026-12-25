verifying "f.c";

extern void take7(int *a) { consumes *a; ensures *a == 7; }
extern void give3(int *a) { produces *a; ensures *a == 3; }
int f(int *o1, int i3) {
    owns o1[0..4];
    owns g5;
    requires 0 <= i3 and i3 < 2;
    requires g5 == 2;
    ensures result == old(o1[1]);
}
