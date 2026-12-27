verifying "block_to_abstract.c";
abstract resource queue(h: struct hd*);
extern void put(struct hd* h, int32* p) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); owns queue(h); }
int32 f(struct hd* h, int32* p, int32* q) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); requires q == p; owns queue(h); ensures 0 == 0; } by { step(put); step_until(function.exit); close(); }
