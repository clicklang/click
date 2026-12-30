verifying "T_two_n_set.c";
extern void un(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); }
extern void lu(uint8* p) { owns uninitialized(p[0..1]); }
extern void fmt(uint8* p, int32 n) { requires 0 <= n; owns uninitialized(p[0..n]); }
extern void lw(uint8* p) { owns p[0..1]; }
extern void lwn(uint8* p, int32 n) { requires 0 <= n; owns p[0..n]; }
resource by(p: uint8*, n: int32) { owns p[0..n]; }
extern void lby(uint8* p, int32 n) { owns by(p, n); }
extern int32 rda(const uint8* p, int32 n) { requires 0 <= n; views p[0..n]; ensures 0 == 0; }
extern int32 rd(uint8* p) { views p[0..1]; }
extern void eat(uint8* p) { consumes p[0..24]; }
int32 f(uint8* p, int32 n) { consumes uninitialized(p[0..24]); requires 0 <= n and n <= 3; ensures 0 == 0; } by { step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; owns p[0..6]; owns p[6..24];  } step_until(function.exit); close(); }
