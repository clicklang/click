verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource w(s: struct n*) { owns *s; owns box(s->d); }
int32 g(struct n* s) { owns w(s); ensures result == result; }
