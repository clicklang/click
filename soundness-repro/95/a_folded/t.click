resource buf(p: int32*) { if p != 0 { owns allocation(p, 4); owns p[0..1]; } }
verifying "t.c";
int32* mk() { produces buf(result); }
int32 f() { ensures true; } by { step(); step(); step(); if p == 0 { step_until(function.exit); close(); } else { unfold(buf(p)); step_until(function.exit); close(); } }
