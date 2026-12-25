verifying "f.c";
extern void cp(int *a, int *b) { owns *a; views *b; ensures *a == old(*b); }
struct h mkh(int *p) { ensures result.p == p; }
extern void fill2(int *a, int n) { requires n >= 0; owns a[0..n]; ensures forall (j: int32) { 0 <= j and j < n implies a[j] == 2 }; }
int f(int i2, int i3) {
    requires 0 <= i2 and i2 < 4;
    requires 0 <= i3 and i3 < 4;
    ensures result == 1;
}
