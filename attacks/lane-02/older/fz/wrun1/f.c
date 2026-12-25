enum es { EA = -1, EB = 200 };
enum eu { UA = 0, UB = 4000000000u };
struct bits0 { unsigned a : 3; unsigned b : 8; int c : 16; };
unsigned f0(long p0) { struct bits0 s; s.a = (p0 >> p0); s.b = (~p0); s.c = (p0 - p0); unsigned long x1 = ((s.b * s.a) >> 0); return x1; }
