verifying "t.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o) { consumes uninitialized(o[0..8]); produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
