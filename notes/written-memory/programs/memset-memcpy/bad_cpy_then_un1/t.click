verifying "t.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
extern void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
