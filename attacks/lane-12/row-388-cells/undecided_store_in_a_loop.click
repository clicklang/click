verifying "undecided_store_in_a_loop.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
int32 f(int32** a, int32 k, int32 n) {
    owns a[0..2]; requires 0 <= k and k < 2;
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        invariant u == 0 or u == 1;
        decreases 3 - i;
    }
    step_until(function.exit);
    close();
}
