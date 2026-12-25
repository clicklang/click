verifying "t.c";
resource w(s: struct n*) { owns *s; }
resource db(s: struct n*) { if s != 0 { owns *s; owns uninitialized(s->d[0..1]); } }
int32 g(struct n* s) { requires s != 0; owns db(s); ensures result == result; }
