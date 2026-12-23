resource cells(d: int32*, occ: int32*) { owns occ[0..2]; forall (k: int32) where 0 <= k and k < 2 { if occ[k] == 0 { owns d[4 * k..4 * k + 4]; } } }
verifying "t.c";
int32 g(int32* d, int32* occ) { consumes cells(d, occ); requires forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 0 }; ensures result == 7; } by { unfold(cells(d, occ)); unfold(cells(d, occ)[..]); step(); step(); close(); }
int32 f(struct s* p, int32* occ) { consumes *p; consumes occ[0..2]; requires forall (k: int32) { 0 <= k and k < 2 implies occ[k] == 0 }; ensures result == 7; } by { step(); fold(cells(p->a, occ)[..]); fold(cells(p->a, occ)); step(); step(); step(); close(); }
