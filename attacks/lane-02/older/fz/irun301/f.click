verifying "f.c";
contract void C2(int32* a) { owns *a; ensures *a == 2; }
extern void touch5(int *a) { owns *a; ensures *a == 5; }
extern void touch(int *a) { owns *a; }
extern void take7(int *a) { consumes *a; ensures *a == 7; }
extern void give(int *a) { produces *a; }
int f(int *o1, int i3, int i4, void (*cb2)(int32*)) {
    owns o1[0..4];
    requires o1[2] == 3;
    requires o1[3] == 2;
    requires 0 <= i3 and i3 < 4;
    requires 0 <= i4 and i4 < 4;
    requires C2(cb2);
    ensures result >= -55;
}
