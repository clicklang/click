verifying "cp.c";
void renew(struct box* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); produces b->p[0..1]; produces allocation(b->p, 4); } by { step(); step(); if n == 0 { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }
int32 f(struct box* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); produces b->p[0..1]; produces allocation(b->p, 4); }
