verifying "f.c";


struct h mkh(int *p) { ensures result.p == p; }
extern void hgg5() { owns g5; }
extern int *idp(int *p) { ensures result == p; }
int f(int *o1, int i3, int *o4) {
    owns o1[0..3];
    owns *o4;
    owns g5;
    requires o1[2] == 3;
    requires 0 <= i3 and i3 < 3;
    requires *o4 == 2;
    ensures result <= 8;
}
