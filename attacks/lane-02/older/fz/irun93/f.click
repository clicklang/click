verifying "f.c";
extern int *anyk1() { produces *result; ensures *result == 1; }
extern int look(int *a) { views *a; ensures result == *a; }
extern void drop(int *a) { consumes *a; }
int f(int *o1, int i2) {
    owns o1[0..4];
    requires o1[2] == 2;
    requires o1[3] == 2;
    requires 0 <= i2 and i2 < 4;
    ensures result >= -85;
}
