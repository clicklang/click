int32 g = 1;
void h(int32* m) { int32 d = 0; while (d == 0) { m[0] = 7; d = 1; } }
int32 f(int32 n, int32* m) { g = 1; h(m); return g; }
