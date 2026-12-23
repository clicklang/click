target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
resource cells(data: int32*, occ: int32*) {
    owns occ[0..1];
    forall (k: int32) where 0 <= k and k < 1 { if occ[k] == 0 { owns data[k..k + 1]; } }
}
resource payload(occ: int32*) { owns occ[0..1]; fact occ[0] == 1; }
resource cleared(occ: int32*, got: int32) { if got != 0 { owns occ[0..1]; fact occ[0] == 0; } }
verifying "t.c";
void* consumer(void* argument) {
    owns (argument as (struct channel *))->done;
    consumes subscriber(&(argument as (struct channel *))->ready, payload((argument as (struct channel *))->occ));
    produces cleared((argument as (struct channel *))->occ, (argument as (struct channel *))->done);
    ensures result == 0;
    ensures (argument as (struct channel *))->done == 0 or (argument as (struct channel *))->done == 1;
} by {
    step(); step(); step(); step();
    branch { true => { fold(cleared(c->occ, c->done)); step(); close(); } false => {} }
    unfold(payload(c->occ));
    step(); step();
    fold(cleared(c->occ, c->done));
    step(); close();
}
void run(struct channel* c, int32* data) {
    consumes c->done;
    consumes c->ready;
    consumes c->occ[0..1];
    requires aligned(&c->ready, 4);
} by {
    step(); step();
    step(atomic_init, { payload: payload(c->occ) });
    step();
    branch { true => { step(); close(); } false => {} }
    step();
    have forall (k: int32) { 0 <= k and k < 1 implies c->occ[k] == 1 } by {
        intro() { intro() { have k == 0; rewrite(k, 0); close(); } }
    }
    fold(cells(data, c->occ)[..]);
    fold(payload(c->occ));
    step(); step(); step();
    branch {
        true => { unfold(cleared(c->occ, got)); unfold(cells(data, c->occ)[0]); step(); }
        false => {}
    }
    step(); close();
}

