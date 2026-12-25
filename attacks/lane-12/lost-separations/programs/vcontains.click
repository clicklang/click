import click::separation;
verifying "vcontains.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void f(struct vec* v, int32* q) { owns s: vecf(v); owns *q; requires 0 < v->cap; requires contains(s, memory(*v)); ensures contains(s, memory(*v)); ensures contains(at(function.entry, s), memory(*v)); }
by { have contains(s, memory(*v)) by { close(); } step(); have contains(s, memory(*v)) by { close(); } with (s) { step(); } have contains(s, memory(*v)) by { close(); } step_until(function.exit); close(); }
