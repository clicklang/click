verifying "param_cell_freed_by_a_later_loop.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* p) { consumes p[0..1]; consumes allocation(p, 4); requires p != 0; }
int32 f(int32** h) {
    owns h[0..1];
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= j and j <= 1;
        decreases 1 - j;
    }
    step_until(function.exit);
    close();
}
