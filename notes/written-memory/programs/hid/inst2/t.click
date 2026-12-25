verifying "t.c";
resource u(p: struct s*) { field n: int32; owns uninitialized(p->a); owns p->b; fact p->b == n; }
int32 f(struct s* p) { consumes h: u(p); ensures result == result; } by { unfold(h); step(); close(); }
