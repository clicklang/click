verifying "f.c";

int f(int *o2) {
    owns *o2;
    owns g3;
    requires *o2 == 1;
    requires g3 == 7;
    ensures result == old(g3);
}
