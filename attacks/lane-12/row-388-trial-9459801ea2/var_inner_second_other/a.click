verifying "a.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* p) { consumes p[0..1]; consumes allocation(p, 4); requires p != 0; }
extern int32 isnull(int32* p) { ensures result == 0 or result == 1; }
extern void tick(int32* count) { owns count[0..1]; }
int32 f(int32** a, int32 k, int32* keep, int32* count) {
    owns a[0..2]; requires 0 <= k and k < 2;
    owns count[0..1];
    ensures true;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant 0 <= j and j <= 1;
                decreases 1 - j;
            }
        }
    }
    step_until(loop(2).entry);
    loop { invariant 0 <= k2 and k2 <= 2; decreases 2 - k2; }
    step_until(function.exit);
    close();
}
