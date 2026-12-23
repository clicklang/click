verifying "t.c";
resource bag(h: struct h*) { owns h->p; owns *(h->p); }
void bump(struct h* h) { owns bag(h); ensures h->p == old(h->p); ensures *(h->p) == 2; } by { unfold(bag(h)); step_until(function.exit); fold(bag(h)); }
int32 caller(struct h* h, int32* q) { owns bag(h); consumes *q; ensures result == 2; } by {
    unfold(bag(h)); step(); step(); fold(bag(h));
    step();
    unfold(bag(h)); step_until(function.exit); fold(bag(h)); close();
}
