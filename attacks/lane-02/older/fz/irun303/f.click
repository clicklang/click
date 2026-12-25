verifying "f.c";
extern void touch(int *a) { owns *a; }
struct h mkh(int *p) { ensures result.p == p; }
int f(int *o2) {
    owns *o2;
    requires *o2 == 7;
    ensures result == old(*o2);
}
