import click::separation;
verifying "vset.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void vset(struct vec* v, int32 i, int32 x, int32* log) {
    owns s: vecf(v); owns *log; requires 0 <= i; requires i < s.len;
    ensures separate(s, memory(*log)); ensures separate(memory(*log), at(function.entry, s));
} by { have separate(memory(*log), s) by { close(); } unfold(s); step(); fold(s); have separate(s, memory(*log)) by { close(); } step_until(function.exit); close(); }
