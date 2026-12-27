verifying "call_both.c";
resource block(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
extern int32* make() { produces block(result); }
extern void drop(int32* p) { consumes block(p); }
extern void scr(int32** o, int32* p) { owns o[0..1]; consumes block(p); }
extern void own(int32** o) { owns o[0..1]; owns block(o[0]); }
extern void ownb(int32** o, int32* b) { owns o[0..1]; owns block(o[0]); owns b[0..1]; }
int32 f(int32** a, int32* z) { owns a[0..1]; consumes block(a[0]);  ensures 0 == 0; }
