verifying "block_consumed.c";
extern void put(struct hd* h, int32* p) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); }
int32 f(struct hd* h, int32* p, int32* q) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); requires q == p;  ensures 0 == 0; } by { step(put); step_until(function.exit); close(); }
