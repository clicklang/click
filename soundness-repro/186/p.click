verifying "p.c";
resource hold(p: int32*) { owns allocation(p, 4); owns p[0..1]; }
resource pack(p: int32*, e: int32) { if e == 0 { owns allocation(p, 4); owns p[0..1]; } }
int32 f(int32* p, int32 e) { consumes hold(p); produces pack(p, e); } by { unfold(hold(p)); step(); branch { true => { step(); fold(pack(p, e)); } false => { step(); fold(pack(p, e)); } } step(); close(); }
int32 g(int32* p) { consumes hold(p); ensures 0 == 0; } by { step(); step(); unfold(pack(p, 1)); step_until(function.exit); close(); }
