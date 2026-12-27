verifying "block_put_get_result.c";
abstract resource queue(h: struct hd*);
extern void put(struct hd* h, int32* p) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); produces queue(h); }
extern int32* take(struct hd* h) { consumes queue(h); produces result[0..1]; produces allocation(result, 4); ensures result != 0; }
int32 f(struct hd* h, int32* p) { requires p != 0; consumes p[0..1]; consumes allocation(p, 4); ensures 0 == 0; } by { step(put); step(); step(take); step_until(function.exit); close(); }
