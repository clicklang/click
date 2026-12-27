verifying "back.c";
resource R(p: struct vec*) { owns *p; owns *p->data; }
void f(struct vec* n, int32* q, int32* z) { owns R(n); owns *q; requires separate(R(n), memory(*z)); ensures separate(R(n), memory(*z)); } by { step(); observe(R(n)); step(); with (R(n)) { step(); } with (R(n)) { step(); } step_until(function.exit); close(); }
