target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
resource ready_payload(q: struct q*) { owns q->payload; }
int32 take(struct q* q) {
    consumes subscriber(&q->ready, ready_payload(q));
    ensures result == 3;
} by {
    step();
    branch { true => { step(); close(); } false => {} }
    unfold(ready_payload(q));
    step(); close();
}
