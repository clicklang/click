verifying "t.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
extern void wr(uint8* q, uint8* s) { consumes uninitialized(q[0..4]); produces q[0..4]; views s[0..4]; }
extern void br(uint8* q, uint8* s) { owns q[0..4]; views s[0..4]; }
extern void unw(uint8* q, uint8* s) { consumes q[0..4]; produces uninitialized(q[0..4]); views s[0..4]; }
extern void rb(uint8* q, uint8* s) { owns uninitialized(q[0..4]); views s[0..4]; }
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
