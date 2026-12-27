verifying "e.c"; resource buf4(p: uint8*) { owns p[0..4]; }
extern void both(const uint8* r, uint8* w) { views r[0..1]; owns buf4(w); ensures r[0] == old(r[0]); }
void f(uint8* p, uint8* q) { requires p == q; owns buf4(q); ensures 0 == 0; } by { step(); step_until(function.exit); close(); }
