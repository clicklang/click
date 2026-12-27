verifying "address_taken_local_freed_by_an_inner_loop.c";
extern int32* make() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }
extern void drop(int32* p) { consumes p[0..1]; consumes allocation(p, 4); requires p != 0; }
int32 f() {
    
    ensures result == 0 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= 3;
        invariant u == 0 or u == 1;
        decreases 3 - i;
        maintain by {
            step_until(loop(1).entry);
            loop {
                invariant 0 <= i and i < 3;
                invariant u == 0 or u == 1;
                invariant 0 <= j and j <= 1;
                decreases 1 - j;
            }
        }
    }
    step_until(function.exit);
    close();
}
