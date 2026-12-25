import click::separation;
verifying "swapv.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void f(struct vec* v, int32* q, int32* z) { owns s: vecf(v); owns *q; requires 0 < v->cap; requires separate(s, memory(*z)); ensures separate(at(function.entry, s), memory(*z)); ensures separate(s, memory(*q)); }
by { with (s) { step(); step(); step(); } have separate(at(function.entry, s), memory(*z)) by { close(); } step_until(function.exit); close(); }
