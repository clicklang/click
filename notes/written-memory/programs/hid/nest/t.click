verifying "t.c";
resource u(p: struct s*) { field n: int32; owns uninitialized(p->a); owns p->b; fact p->b == n; }
resource o(p: struct s*) { field m: int32; owns i: u(p); fact i.n == m; }
int32 f(struct s* p) { consumes h: o(p); ensures result == result; } by { let { i: k } = unfold(h); unfold(k); step(); close(); }
