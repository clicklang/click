target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource P(g: int32*) { owns *g; fact *g == 42; }
struct ch* mk(int32* g) {
    requires g == g;
    produces subscriber(&result->ready, P(g));
} by { step(); step(); step(); step(atomic_init, { payload: P(g) }); step(); close(); }
int32 dirty() { ensures result == 14; }
int32 run(int32* g) {
    requires g == g;
    ensures result == 42;
} by {
    step(); step(); step(); step(); step(); step(); step();
    branch { true => { unfold(P(g)); step(); close(); } false => { } }
    step(); close();
}
