verifying "t.c";
resource box(q: int32*) { owns *q; }
extern void fill(uint8* q) { consumes uninitialized(q[0..2]); produces q[0..2]; }
int32 f(int32* p, uint8* z, uint8* x) { consumes uninitialized(x[0..2]); consumes z[0..2]; requires x == (p as (uint8 *)); requires z == (p as (uint8 *)) + 2; ensures result == result; } by { step(); fold(box(p)); unfold(box(p)); step_until(function.exit); close(); }
