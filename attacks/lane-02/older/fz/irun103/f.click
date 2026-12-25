verifying "f.c";
extern int look(int *a) { views *a; ensures result == *a; }
extern int *idp(int *p) { ensures result == p; }
extern int *anyk1() { produces *result; ensures *result == 1; }
extern void drop(int *a) { consumes *a; }
int f(int *o1, int i3) {
    owns o1[0..4];
    requires o1[0] == 1;
    requires o1[2] == 2;
    requires o1[3] == 5;
    requires 0 <= i3 and i3 < 4;
    ensures result == old(o1[3]);
}
