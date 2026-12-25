import click::separation;
verifying "vpush.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void vpush(struct vec* v, int32 x, int32* log) {
    consumes s: vecf(v); owns *log; requires v->len < v->cap;
    produces t: vecf(v); ensures t.len == old(s.len) + 1;
    ensures separate(t, memory(*log)); ensures separate(memory(*log), at(function.entry, s));
} by { have separate(memory(*log), s) by { close(); } unfold(s); step(); step(); let t = fold(vecf(v), { len: s.len + 1 }); have separate(t, memory(*log)) by { close(); } step_until(function.exit); close(); }
