verifying "t.c";
resource text(p: const uint8*) { owns p[0..4]; }
int32 first(const uint8* s) { views text(s); ensures 0 == 0; }
int32 run() { ensures 0 == 0; } by { step(); step(); fold(text(tmp)); step_until(function.exit); close(); }
