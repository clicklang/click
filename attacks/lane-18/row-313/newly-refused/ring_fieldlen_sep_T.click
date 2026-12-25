verifying "ring_fieldlen_sep_T.c";
resource ring(r: struct ring*) { field cap: int32; owns r->head; owns r->count; owns r->cap; owns r->slots; owns (r->slots)[0..cap]; fact r->cap == cap; fact 0 <= r->count; fact r->count <= cap; fact 0 <= r->head; fact r->head < cap; }
int32 f(struct ring* r, int32* y) { owns v: ring(r); requires separate(v, memory(*y)); } by { with(v) { step(); } have separate(v, memory(*y)) by close(); step_until(function.exit); close(); }
