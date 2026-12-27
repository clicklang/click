verifying "h.c"; resource buf4(p: uint8*) { owns p[0..4]; } resource keep(p: uint8*) { views p[0..1]; }
extern void hold(const uint8* p) { views p[0..1] as input; produces keep(p) from input; }
void f(uint8* p) { owns buf4(p); ensures 0 == 0; } by { with (buf4(p)) { step(); step(); } step_until(function.exit); close(); }
