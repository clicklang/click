verifying "f.c";
struct h mkh(int *p) { ensures result.p == p; }
extern void touch(int *a) { owns *a; }
int f(int *o2) {
    owns *o2;
    ensures result == old(*o2);
}
