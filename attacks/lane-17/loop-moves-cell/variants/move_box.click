verifying "move_box.c";
resource buf(h: struct s*) { owns *h; owns h->d[0..1]; }
resource cell(p: int32*) { owns *p; }
resource box(h: struct s*) { owns *h; owns cell(h->d); }
extern void take(int32* p) { consumes *p; }
extern void swallow(struct s* h, int32* p) { consumes *p; owns buf(h); ensures h->d == p; }
int32 f(struct s* h, int32* p, int32* a, int32 n) { requires aligned(h, 8); owns box(h); owns *p;  ensures 0 == 0; } by { step(); step(); loop { decreases 1 - i; invariant i <= 1;  maintain by { step(); unfold(box(h)); step(); fold(cell(h->d)); fold(box(h)); } } step_until(function.exit); close(); }
