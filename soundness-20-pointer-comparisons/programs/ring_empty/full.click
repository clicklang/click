verifying "t.c";
int32 f(struct ring* r) { views *r; views (r->rd)[0..1]; views (r->wr)[0..1]; ensures result == 0 or result == 1; }
