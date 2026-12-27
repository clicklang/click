verifying "F_move_brk_own_3.c";
resource two(p: int32*) { owns *p; fact *p == 2; }
resource cell(p: int32*) { owns *p; }
resource buf(s: struct s*) { owns *s; owns s->d[0..s->n]; }
extern void take(int32* p) { consumes *p; }
extern void give(int32* p) { produces *p; }
extern void take_two(int32* p) { consumes two(p); }
extern void take_cell(int32* p) { consumes cell(p); }
extern void set2(int32* p) { owns *p; ensures *p == 2; }
extern int32 peek(int32* p) { views *p; ensures result == *p; }
extern void use_two(int32* p) { owns two(p); }
int32 f(struct s* s, int32* p, int32* q, int32 n) { requires 0 <= n; requires n <= 4; requires aligned(s, 8); owns buf(s); requires s->d == p; requires s->n == 1; consumes q[0..1]; ensures separate(buf(s), memory(p[0])); } by { with (buf(s)) { loop { decreases 1; invariant s->n == 1; } } step_until(function.exit); close(); }
