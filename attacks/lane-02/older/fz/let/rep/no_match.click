verifying "p.c";
uint32 inc(uint32 n) { ensures result == 0 implies n + 1 == 0; }
