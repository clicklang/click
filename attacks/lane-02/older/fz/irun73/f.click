verifying "f.c";
extern int look(int *a) { views *a; ensures result == *a; }
int f(int *o1, int i2, int *o3) {
    owns o1[0..4];
    owns *o3;
    owns g4;
    requires o1[1] == 1;
    requires o1[2] == 1;
    requires o1[3] == 7;
    requires 0 <= i2 and i2 < 4;
    requires g4 == 3;
    ensures result == old(o1[0]);
}
