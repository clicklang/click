verifying "ok_fold_kb.c";
resource rb(h: struct h*) { owns *h; owns h->r[0..1]; }
resource rx(h: struct h*) { owns *h; owns h->r->x; }
resource one(o: struct record*) { owns *o; }
extern void copy1(struct record* d) { owns *d; }
extern void sw(struct h* h, struct record* r) { consumes *r; owns rb(h); ensures h->r == r; }
extern void swx(struct h* h, struct record* r) { consumes r->x; owns rx(h); ensures h->r == r; }
extern void rs(struct h* h, struct record* r) { requires h->r == r; owns rb(h); produces *r; }
extern void rsx(struct h* h, struct record* r) { requires h->r == r; owns rx(h); produces r->x; }
extern void setx(struct record* r) { owns r->x; }
extern void setc(struct record* r) { owns r->c; }
extern void tx(struct record* r) { consumes r->x; }
extern void bytes(uint8* p) { owns p[0..8]; }
extern void tbyte(uint8* p) { consumes p[1..2]; }
int32 f(struct h* h, struct record* o, int32 k) { requires aligned(h, 8); requires 0 <= k and k < 3; requires aligned(o + k, 4); requires aligned(o + (k + 1), 4); requires aligned(o, 4); owns o[k..k+1]; owns rb(h);  ensures 0 == 0; } by { step(); step(); loop { decreases 2 - i; invariant 0 <= i and i <= 2; maintain by { step(); step(); fold(one(o + k)); unfold(one(o + k)); } } step_until(function.exit); close(); }
