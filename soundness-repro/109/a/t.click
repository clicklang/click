target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource P(q: struct ch*) { views q->n; owns q->m; fact q->n == 1; }
void pub(struct ch* q) {
    consumes publisher(&q->ready, P(q));
    views q->n;
    consumes q->m;
    requires q->n == 1;
} by { fold(P(q)); step(); step(); close(); }
int32 run(struct ch* q) {
    consumes q->ready; owns q->n; consumes q->m;
    requires aligned(&q->ready, 4);
    ensures result == 1;
} by {
    step();
    step(atomic_init, { payload: P(q) });
    step(); step(); step(); step(); step(); step();
    branch { true => { unfold(P(q)); step(); close(); } false => { } }
    step();
    close();
}
