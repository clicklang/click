verifying "f.c";
extern int *idp(int *p) { ensures result == p; }
int f(int *o1, int i2) {
    owns o1[0..4];
    requires o1[0] == 7;
    requires o1[1] == 1;
    requires 0 <= i2 and i2 < 4;
    ensures result == 3;
}
