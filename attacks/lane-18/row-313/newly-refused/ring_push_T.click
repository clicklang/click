verifying "ring_push_T.c";
resource ring(r: struct ring*) { field cap: int32; owns r->head; owns r->count; owns r->cap; owns r->slots; owns (r->slots)[0..r->cap]; fact r->cap == cap; fact 0 <= r->count; fact r->count <= cap; fact 0 <= r->head; fact r->head < cap; }
void push(struct ring* r, int32 x, int32* y) { owns v: ring(r); requires separate(v, memory(*y)); ensures separate(v, memory(*y)); } by { with(v) { step(); } step_until(function.exit); close(); }
