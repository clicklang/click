verifying "f.c";
struct h mkh(int *p) { ensures result.p == p; }
extern int *anyk3() { produces *result; ensures *result == 3; }
extern int *idp(int *p) { ensures result == p; }
extern void drop(int *a) { consumes *a; }
int f(int *o1) {
    owns o1[0..3];
    requires o1[2] == 2;
    ensures result == old(o1[1]);
}
