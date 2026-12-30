resource buf(t: struct S*) { owns *t; owns t->data[0..4]; }
verifying "T_mal_lf_k_pp.c";
extern uint8* xalloc() { produces result[0..4]; produces allocation(result, 4); ensures result != 0; }
extern void mk(uint8** out) { owns out[0..1]; produces out[0][0..4]; produces allocation(out[0], 4); ensures out[0] != 0; }
extern void drop(uint8* a) { consumes a[0..4]; consumes allocation(a, 4); }
extern void nop() { ensures 0 == 0; }
extern void bump(struct S* t) { owns t->n; }
extern void touch(struct S* t) { owns *t; ensures t->data == old(t->data); ensures t->next == old(t->next); ensures t->slot == old(t->slot); ensures t->u == old(t->u); }
extern void grow(struct S* t) { owns *t; owns t->data[0..4]; ensures t->next == old(t->next); ensures t->slot == old(t->slot); ensures t->u == old(t->u); }
extern void growb(struct S* t) { owns buf(t); }
extern void fill(uint8* p) { owns p[0..4]; }
int32 f(struct S* t, struct S* w, uint8* r, int32 c) { owns *t; owns t->data[0..4]; ensures 0 == 0; } by { step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); branch { true => { step_until(function.exit); close(); } false => { } } step_until(loop(0).entry); loop { owns *t; owns t->data[0..4]; owns p[0..4]; invariant t->data == at(loop(0).entry, t->data); invariant t->u == at(loop(0).entry, t->u); invariant 0 <= i and i <= 3; decreases 3 - i; } step_until(function.exit); close(); }
