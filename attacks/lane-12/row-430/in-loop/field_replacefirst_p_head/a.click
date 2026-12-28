verifying "t.c";
resource blk(q: int32*) { field v: int32; owns q[0..1]; owns allocation(q, 4); fact q != 0; }
extern int32* mk() { produces h: blk(result); }
extern void drop(int32* n) { consumes h: blk(n); }
int32 f(int32* p, int32* r, int32 k) {
    consumes w: blk(p);
    consumes x: blk(r);
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases k;
        owns w: blk(c);
        maintain by {
            step();
            step();
            let { h: b182 } = step(mk, {});
            step();
            step(drop, { h: w });
            step();
            step_until(loop.back_edge);
        }
    }
    step();
    step(drop, { h: w });
    step(drop, { h: x });
    step_until(function.exit);
    close();
}
