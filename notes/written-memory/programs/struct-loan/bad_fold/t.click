verifying "t.c";
resource by(o: uint8*) { owns o[0..8]; }
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { consumes o[0..8]; produces by(o); requires aligned(o, 4); } by { step_until(function.exit); fold(by(o)); close(); }
