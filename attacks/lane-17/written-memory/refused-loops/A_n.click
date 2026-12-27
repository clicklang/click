verifying "A_n.c";
extern void un(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void lu(uint8* p) { owns uninitialized(p[0..1]); }
extern void fmt(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
extern void lw(uint8* p) { owns p[0..1]; }
extern void lwn(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
int32 f(uint8* p, uint8* q, int32 n, int32 c) { owns p[0..12]; requires 0 <= n and n <= 10;  ensures 0 == 0; } by { step(); step(); loop { decreases 3 - i; invariant 0 <= i and i <= 3;  } step_until(function.exit); close(); }
