struct holder { int count; int *target; };
void mk(struct holder *h);
void rm(struct holder *h);
int f(struct holder *h) { int *a; int *b; mk(h); a = h->target; rm(h); mk(h); b = h->target; if (a == b) return 5; return 7; }
