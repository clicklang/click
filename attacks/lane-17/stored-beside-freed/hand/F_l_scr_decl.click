verifying "F_l_scr_decl.c";
resource block(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
resource blockv(p: int32*) { field v: int32; owns p[0..4]; owns allocation(p, 16); fact p != 0; fact p[0] == v; }
extern int32* make() { produces block(result); }
extern int32* remake(int32* p) { consumes block(p); produces block(result); }
extern int32* remakeb(int32* p, int32* b) { consumes block(p); owns b[0..1]; produces block(result); ensures b[0] == 7; }
extern void drop(int32* p) { consumes block(p); }
extern void dropr(int32* p) { consumes p[0..4]; consumes allocation(p, 16); }
extern void drophalf(int32* p) { consumes p[0..2]; consumes p[2..4]; consumes allocation(p, 16); }
extern void dropb(int32* p, int32* b) { consumes block(p); owns b[0..1]; }
extern void dropb7(int32* p, int32* b) { consumes block(p); owns b[0..1]; ensures b[0] == 7; }
extern void dropin(int32* p, int32* b) { consumes block(p); views b[0..1]; }
extern void tidy(int32** o, int32* p) { views o[0..1]; consumes block(p); owns block(o[0]); }
extern void redo(int32** o, int32* p) { owns o[0..1]; consumes block(p); owns block(o[0]); }
extern void scr(int32** o, int32* p) { owns o[0..1]; consumes block(p); }
extern void dropcell(int32** o) { consumes o[0..2]; consumes allocation(o, 16); }
extern void moveout(int32** o, int32* p) { consumes o[0..2]; consumes allocation(o, 16); consumes block(p); }
extern void free2(int32* p, int32* q, int32* b) { consumes block(p); consumes block(q); owns b[0..1]; }
int32 f(int32** a, int32* b, int32* c, int32* p, int32* q, int32 i) { requires aligned(a, 8); owns a[0..1]; owns block(a[0]);  ensures 0 == 0; } by { step(); step(); loop { owns a[0..1]; owns block(a[0]); invariant 0 <= n and n <= 3; decreases 3 - n; } step_until(function.exit); close(); }
