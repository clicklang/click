verifying "f.c";
extern void touch3(int *a) { owns *a; ensures *a == 3; }
contract void C2(int32* a) { owns *a; ensures *a == 2; }
int f(int *o3, void (*cb2)(int32*)) {
    owns *o3;
    requires C2(cb2);
    ensures result == 7;
}
