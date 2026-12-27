verifying "block_put_get.c";
abstract resource held(h: struct hd*, p: int32*);
extern void put(struct hd* h, int32* p) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); produces held(h, p); }
extern void take(struct hd* h, int32* p) { consumes held(h, p); produces p[0..1]; produces allocation(p, 4); }
int32 f(struct hd* h, int32* p, int32* q) { requires p != 0; owns p[0..1]; owns allocation(p, 4); requires q == p; ensures 0 == 0; } by { step(put); step(take); step_until(function.exit); close(); }
