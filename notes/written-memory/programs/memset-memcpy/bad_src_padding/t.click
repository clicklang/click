verifying "t.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
extern void cp(struct rc* d) { owns *d; }
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); owns s[0..8]; requires aligned(s, 4); produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
