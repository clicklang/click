import click::separation;
verifying "vfillf_named.c";
resource vecf(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->cap]; fact p->len == len; fact 0 <= p->len; fact p->len <= p->cap; fact p->cap <= 1000; }
void vfill(struct vec* v, int32 n, int32* log) {
    owns s: vecf(v); owns *log; requires 0 <= n; requires n <= s.len;
    ensures separate(s, memory(*log));
} by {
    have separate(memory(*log), s) by { close(); }
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i; invariant i <= n; invariant n <= s.len; 
        decreases n - i;
        owns s: vecf(v); owns *log;
        maintain by { unfold(s); step(); fold(s); have separate(s, memory(*log)) by { close(); } step(); step(); close(); }
    }
    have separate(memory(*log), at(function.entry, s)) by { close(); } step_until(function.exit); close();
}
