verifying "t.c";
int32 f(struct b* b) { owns *b; views (b->s)[0..16]; requires b->end == b->s + 16; requires exists (k: int32) { 0 <= k and k <= 16 and b->cur == b->s + k }; ensures result == 0 or result == 1; requires b->cur == b->end or address(b->cur) != address(b->end); }
