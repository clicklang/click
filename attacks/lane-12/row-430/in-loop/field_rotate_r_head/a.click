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
        owns x: blk(d);
        maintain by {
            step();
            step();
            step();
            step();
            step();
            step(drop, { h: w });
            let { h: b340 } = step(mk, {});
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
