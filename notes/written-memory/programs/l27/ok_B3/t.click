verifying "t.c";
resource wq(q: struct q*) { owns *q; }
void f(struct q* q) { consumes uninitialized(*q); produces wq(q); } by { step_until(function.exit); fold(wq(q)); close(); }
