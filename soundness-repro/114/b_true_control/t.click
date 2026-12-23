target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource P(g: int32*) { owns *g; fact *g == 42; }
int32 run(struct ch* p, int32* g) {
    consumes p->ready;
    requires aligned(&p->ready, 4);
    ensures result == 42;
} by {
    step();
    step(atomic_init, { payload: P(g) });
    step(); step();
    branch { true => { unfold(P(g)); step(); close(); } false => { } }
    step(); close();
}
