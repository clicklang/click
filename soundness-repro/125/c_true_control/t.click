target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
void *worker(void *p) { owns (p as (struct cell *))->value; }
void sink(struct cell *p) { consumes p->value; }
int32 run(struct cell *p) { consumes p->value; ensures result == 0 or result == 1;
} by {
    step(); step(); step(); step(); step(); step();
    if rc == 0 {
        step_until(loop(0).entry);
        loop { invariant 0 <= i and i <= 2; decreases 2 - i; }
        step(); step(); step(); close();
    } else { step(); step(); close(); }
}
