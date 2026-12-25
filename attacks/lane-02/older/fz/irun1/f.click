verifying "f.c";
int f(int *o1, int i3) {
    owns o1[0..2];
    owns g5;
    requires 0 <= i3 and i3 < 2;
    ensures result <= 0;
}
