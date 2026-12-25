verifying "f.c";

int f(int *o1, int *o3) {
    owns o1[0..2];
    owns *o3;
    requires o1[0] == 1;
    requires *o3 == 7;
    ensures result == 1;
}
