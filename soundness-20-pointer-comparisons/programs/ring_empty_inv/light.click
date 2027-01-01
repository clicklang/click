verifying "t.c";
int32 f(struct ring* r) { views *r; views (r->b)[0..8]; requires exists (k: int32) { 0 <= k and k < 8 and r->rd == r->b + k }; requires exists (j: int32) { 0 <= j and j < 8 and r->wr == r->b + j }; ensures result == 0 or result == 1; requires r->rd == r->wr or address(r->rd) != address(r->wr); }
