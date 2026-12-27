verifying "ok_fold_unfold.c";
resource cell(p: int32*) { owns *p; }
resource cell2(p: int32*) { owns *p; }
resource val(p: int32*) { field v: int32; owns *p; fact *p == v; }
resource out(p: int32*) { owns cell(p); }
resource pr(p: int32*, q: int32*) { owns cell(p); owns cell(q); }
resource opt(p: int32*, k: int32) { if k == 1 { owns *p; } }
resource rng(p: int32*, k: int32) { owns p[0..k]; }
extern void take(int32* p) { consumes *p; }
extern void take_cell(int32* p) { consumes cell(p); }
extern void take2(int32* p) { consumes cell2(p); }
extern void swap(int32* p, int32* q) { consumes *p; consumes cell(q); produces cell(p); }
int32 f(int32* p, int32* q, int32 n, int32 k) { owns out(p); ensures 0 == 0; } by { step(); step(); with (out(p)) { if n == 0 { loop { decreases 2 - i; invariant i <= 2;  maintain by { step(); unfold(cell(p)); step(); fold(cell(p)); } } } else { loop { decreases 2 - i; invariant i <= 2;  maintain by { step(); unfold(cell(p)); step(); fold(cell(p)); } } } } step_until(function.exit); close(); }
