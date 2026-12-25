verifying "t.c";
resource rr(d: struct rc*) { owns *d; }
void f(struct rc* d) { consumes uninitialized(*d); produces rr(d); } by { step_until(function.exit); fold(rr(d)); close(); }
