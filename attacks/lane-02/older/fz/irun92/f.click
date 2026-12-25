verifying "f.c";
extern void fill3(int *a, int n) { requires n >= 0; owns a[0..n]; ensures forall (j: int32) { 0 <= j and j < n implies a[j] == 3 }; }
int f(int *o1, int i3) {
    owns o1[0..4];
    requires o1[0] == 2;
    requires o1[2] == 2;
    requires o1[3] == 3;
    requires 0 <= i3 and i3 < 4;
    ensures result >= 3;
}
