verifying "f.c";
extern void touch1(int *a) { owns *a; ensures *a == 1; }
extern void touch7(int *a) { owns *a; ensures *a == 7; }
int f() {
    owns g1;
    requires g1 == 7;
    ensures result == old(g1);
} by {
    step_until(loop(0).entry);
    loop {
        decreases 2 - i;
        invariant 0 <= i and i <= 2;
    }
}
