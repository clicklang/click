verifying "X_nest_outer_bad_0.c";
resource two(p: int32*) { owns *p; fact *p == 2; }
resource cell(p: int32*) { owns *p; }
resource outer(p: int32*, q: int32*) { owns two(p); owns *q; fact *q == 5; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
extern void take_two(int32* p) { consumes two(p); }
extern void take_cell(int32* p) { consumes cell(p); }
extern void set2(int32* p) { owns *p; ensures *p == 2; }
extern int32 peek(int32* p) { views *p; ensures result == *p; }
extern void use_two(int32* p) { owns two(p); }
int32 f(int32* p, int32* q, int32 n) { requires 0 <= n; requires n <= 4; owns outer(p, q); ensures 0 == 0; } by { with (outer(p, q)) { with (two(p)) { loop { decreases 1; invariant *p == 2; invariant *q == 5; } } } step_until(function.exit); close(); }
