verifying "t.c";
resource box(q: int32*) { owns *q; }
int32 f(int32* p, uint8* x, uint8* z, int32 k) { consumes x[0..2]; consumes uninitialized(z[0..2]); requires x == (p as (uint8 *)); requires k == 2; requires z == x + k; ensures result == result; } by { fold(box(p)); unfold(box(p)); step_until(function.exit); close(); }
