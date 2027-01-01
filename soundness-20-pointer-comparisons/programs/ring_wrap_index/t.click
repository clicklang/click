verifying "t.c";
void f(struct ring* r) { owns *r; requires 0 <= r->cur and r->cur < r->n and r->n <= 100; views (r->base)[0..r->n]; }
