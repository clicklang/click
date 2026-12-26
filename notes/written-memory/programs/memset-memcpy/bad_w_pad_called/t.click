verifying "t.c";
resource bi(o: int32*) { owns o[0..2]; }
extern void cp(struct rc* d) { owns *d; }
void f(int32* o, struct rc* s) { consumes uninitialized(o[0..2]); owns *s; produces bi(o); ensures 0 == 0; } by { step_until(function.exit); fold(bi(o)); close(); }
