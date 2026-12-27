verifying "field.c";
resource R(p: struct vec*) { field k: int32; owns *p; owns *p->data; fact 0 <= k; }
void f(struct vec* n, int32* q, int32* z) { owns r: R(n); views *q; requires separate(r, memory(*z)); ensures separate(r, memory(*z)); } by { branch ensuring { owns r: R(n); fact separate(r, memory(*z)); } { true => { with (r) { step(); } have separate(r, memory(*z)) by close(); } false => { with (r) { step(); } have separate(r, memory(*z)) by close(); } } step_until(function.exit); close(); }
