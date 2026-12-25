verifying "f.c";
struct h mkh(int *p) { ensures result.p == p; }
int f(int i2, int *o4) {
    owns *o4;
    owns g5;
    requires 0 <= i2 and i2 < 4;
    ensures result == old(g5);
}
