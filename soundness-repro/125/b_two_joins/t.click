target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "t.c";
void *worker(void *p) { owns (p as (struct cell *))->value; }
void sink(struct cell *p) { consumes p->value; }
int32 run(struct cell *p) { consumes p->value; ensures result == 0 or result == 1; }
