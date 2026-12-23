verifying "t.c";
resource bag(h: struct h*) { owns h->p; owns *(h->p); }
int32 f(struct h* h, int32* q, int32* o) { requires h->p == o; owns bag(h); consumes *q; produces *o; ensures result == 0; } by {
    unfold(bag(h)); step(); fold(bag(h));
    step_until(function.exit); close();
}
