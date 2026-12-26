verifying "t.c";
resource bx(o: uint8*) { owns o[0..8]; }
resource one(o: uint8*) { owns *o; }
void f(uint8* o, const uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces bx(o); } by { step(); fold(one(o)); step(); unfold(one(o)); step_until(function.exit); fold(bx(o)); close(); }
