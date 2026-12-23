verifying "a.c";
int32 f(struct u* a, struct u* b) { owns a->tag; owns a->w.i; owns b->tag; owns b->w.i; requires a->w.i == 1; requires b->w.i == 2; ensures result == 2; } by { step_until(loop(0).entry); loop { invariant b->w.i == 2; invariant a->w.i == 1; invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }
