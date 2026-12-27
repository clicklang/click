verifying "field.c";
resource R(p: struct vec*) { field k: int32; owns *p; owns *p->data; fact 0 <= k; }
void f(struct vec* n, int32* q, int32* z) { owns r: R(n); views *q; requires separate(r, memory(*z)); ensures separate(r, memory(*z)); } by { if *q > 0 { step(); with (r) { step(); } } else { step(); with (r) { step(); } } step_until(function.exit); close(); }
