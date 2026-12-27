verifying "W_with.c";
extern void un(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void lu(uint8* p) { owns uninitialized(p[0..1]); }
extern void fmt(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
extern void lw(uint8* p) { owns p[0..1]; }
extern void lwn(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
resource by(p: uint8*, n: int32) { owns p[0..n]; }
extern void lby(uint8* p, int32 n) { owns by(p, n); }
extern int32 rda(const uint8* p, int32 n) { requires 0 <= n; views p[0..n]; ensures 0 == 0; }
int32 f(uint8* p, uint8* q, int32 n, int32 c) { owns p[0..12]; views q[0..12];  ensures 0 == 0; } by { step(); step(); fold(by(p, 12)); loop { decreases 3 - i; invariant 0 <= i and i <= 3; owns by(p, 12); maintain by { with (by(p, 12)) { step(); } step(); } } unfold(by(p, 12)); step_until(function.exit); close(); }
