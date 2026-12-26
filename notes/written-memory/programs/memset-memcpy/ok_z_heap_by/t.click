verifying "t.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
extern void sink(uint8* o) { owns by(o, 8); }
void f(uint8* s) { views s[0..8]; } by { step(); step(); branch { true => { step(); close(); } false => {} } step(); fold(by(o, 8)); step(); unfold(by(o, 8)); step_until(function.exit); close(); }
