verifying "prog.c";
resource r(p: uint8*, n: uint32, x: int32) { owns p[0u32..n]; fact (x as uint32) < n; fact p[x] == 5; }
int32 f(uint8* p) { owns p[0u32..4294967295u32]; owns p[-8..0]; ensures result == 5; } by { step(); have p[-2] == 5; fold(r(p, 4294967295u32, -2)); step(); unfold(r(p, 4294967295u32, -2)); step(); close(); }
int32 run() { ensures result == 5; }
