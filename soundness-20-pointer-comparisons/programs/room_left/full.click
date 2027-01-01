verifying "t.c";
int32 f(struct b* b) { owns *b; views (b->cur)[0..1]; views (b->end)[0..1]; ensures result == 0 or result == 1; }
