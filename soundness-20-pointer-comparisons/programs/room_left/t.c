struct b { unsigned char *cur; unsigned char *end; };
int f(struct b *b) { if (b->cur == b->end) return 0; return 1; }
