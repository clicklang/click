verifying "f.c";
contract void C1(int32* a) { owns *a; ensures *a == 1; }
int f(int *o1, int *o3, void (*cb1)(int32*)) {
    owns o1[0..4];
    owns *o3;
    requires o1[0] == 3;
    requires o1[2] == 3;
    requires o1[3] == 3;
    requires C1(cb1);
    ensures result == old(*o3);
}
