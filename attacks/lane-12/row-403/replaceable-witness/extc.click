verifying "q.c";
resource r(b: struct box*) { owns *b; let q: int32* where b->p == q; }
extern void set(struct box* b, int32* n) { owns r(b); ensures b->p == n; }
int32 g(struct box* b, int32* n) { owns r(b); ensures b->p == n; ensures result == 1; }
