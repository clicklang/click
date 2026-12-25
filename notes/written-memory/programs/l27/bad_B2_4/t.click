verifying "t.c";
resource ws(s: struct s*) { owns *s; }
void f(struct s* s) { consumes uninitialized(*s); produces ws(s); } by { step_until(function.exit); fold(ws(s)); close(); }
