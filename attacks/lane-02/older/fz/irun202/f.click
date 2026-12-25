verifying "f.c";
extern int *idp(int *p) { ensures result == p; }
int f() {
    ensures result == 3;
}
