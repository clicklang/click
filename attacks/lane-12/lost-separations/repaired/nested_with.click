import click::separation;
verifying "nested_with.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
resource boxf(p: struct box*) { field size: int32; owns *p; owns inner: vecf(p->v); fact inner.len == size; }
void f(struct box* b, int32* q) { owns o: boxf(b); owns *q; requires 0 < o.size; ensures separate(o, memory(*q)); ensures separate(memory(*q), at(function.entry, o)); }
by { have separate(memory(*q), o) by { close(); } let { inner: w } = unfold(o); unfold(w); step(); fold(w); have separate(w, memory(*q)) by { close(); } step(); have separate(w, memory(*b)) by { close(); } fold(o); have separate(o, memory(*q)) by { close(); } step_until(function.exit); close(); }
