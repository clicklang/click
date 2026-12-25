verifying "f.c";
extern void touch(int *a) { owns *a; }
extern int look(int *a) { views *a; ensures result == *a; }
struct h mkh(int *p) { ensures result.p == p; }
int f() {
    ensures result <= 37;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
    }
}
