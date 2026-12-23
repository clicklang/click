resource holder_of(h: struct holder*) { owns *h; let cell: int32* where h->target == cell; }
extern void mk(struct holder* h) { requires h != 0; consumes *h; produces holder_of(h); }
extern void rm(struct holder* h) { requires h != 0; consumes holder_of(h); produces *h; }
verifying "x1.c";
int32 f(struct holder* h) { requires h != 0; consumes *h; produces holder_of(h); ensures result == 5; } by { step(); step(); step(); unfold(holder_of(h)); step(); fold(holder_of(h)); step(); step(); unfold(holder_of(h)); step(); have a == b; fold(holder_of(h)); step_until(function.exit); close(); }
