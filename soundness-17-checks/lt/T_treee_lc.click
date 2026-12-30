resource list(h: struct N*) { if h != 0 { owns *h; owns allocation(h, sizeof(struct N)); owns list(h->next); } }
resource tree(h: struct N*) { if h != 0 { owns *h; owns allocation(h, sizeof(struct N)); owns tree(h->left); owns tree(h->right); } }
resource buf(b: struct B*) { owns *b; owns b->data[0..1]; owns allocation(b->data, 4); }
verifying "T_treee_lc.c";
extern void log_it() { ensures 0 == 0; }
extern void visit(struct N* h) { owns list(h); }
extern void fill(int32* p) { owns p[0..1]; }
extern void count(int32* k) { owns k[0..1]; }
extern struct N* node() { produces *result; produces allocation(result, sizeof(struct N)); ensures result != 0; }
extern struct N* push(struct N* h) { consumes list(h); produces list(result); ensures result != 0; }
extern int32* more(int32* old) { consumes old[0..1]; consumes allocation(old, 4); produces result[0..1]; produces allocation(result, 4); ensures result != 0; }
struct N* f(struct N* l, struct N* r, int32* k, int32 c) { consumes tree(l); consumes tree(r); produces tree(result); owns k[0..1]; ensures 0 == 0; } by {  step_until(loop(0).entry); loop { owns k[0..1]; invariant 0 <= i and i <= 3; decreases 3 - i; } step_until(function.exit); fold(tree(result)); close(); }
