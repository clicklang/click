verifying "undecided_store_after_free_no_loop.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
int32 f(int32** a, int32 k, int32 n) {
    owns a[0..2]; requires 0 <= k and k < 2;
    ensures result == 0 or result == 1;
} by {
    step_until(function.exit);
    close();
}
