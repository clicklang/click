verifying "f.c";
extern void fill5(int *a, int n) { requires n >= 0; owns a[0..n]; ensures forall (j: int32) { 0 <= j and j < n implies a[j] == 5 }; }
int f(int *o2) {
    owns *o2;
    ensures result == old(*o2);
}
