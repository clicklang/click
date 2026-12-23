verifying "rh5.c";
resource r(p: int32*, x: int32) { owns p[0..1]; fact x <= 1; fact forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) }; }
int32 g(int32* p, int32 x) { requires x == -1; owns p[1..2]; owns r(p, x); ensures result == 1; } by { have 1u32 < x; instantiate(forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) }, 1u32); have p[1] == 1; step(); }
int32 f(int32* p, int32 x) { requires x == -1; owns p[1..2]; consumes p[0..1]; requires p[1] == 1; produces r(p, x); ensures result == 1; } by { have forall (k: uint32) { k < x implies (k == 1u32 implies p[k] == 1) }; fold(r(p, x)); step(); step(g); step(); }
