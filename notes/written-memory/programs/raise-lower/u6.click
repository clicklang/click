verifying "u6.c";
resource cell(p: int32*) { field value: int32; owns *p; fact defined(*p); fact *p == value; }
extern void h(int32* z) { owns c: cell(z); ensures c.value == old(c.value); }
int32 w(int32* p) { owns c: cell(p); ensures true; } by {
 step(h, { c: c });
 let { value: v } = unfold(c);
 let c = fold(cell(p), { value: v });
 step(); close(); }
