import click::separation;
verifying "g5--swapremove_len__containsFALSE.c";
resource R(p: struct vec*) { field len: int32; owns *p; owns p->data[0..p->len]; fact p->len == len; fact 0 <= p->len; fact p->len <= 1000; }
void f(struct vec* n, int32* q, int32* z, int32 k, int32* w, int32* d) {
consumes l: R(n);
owns *q;
requires 0 <= k;
requires k < n->len;
produces t: R(n);
requires contains(l, memory(*z));
ensures contains(t, memory(*z));
} by {
unfold(l);
step();
step();
let t = fold(R(n), { len: l.len - 1 });
step_until(function.exit);
close();
}
