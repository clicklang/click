void d(int32* p) { free(p); }
void keep(int32* p) { }
void w(int32* p) { *p = 9; }
int32* id(int32* p) { return p; }
int32 isnull(int32* p) { if (p == 0) { return 1; } return 0; }
int32 f() { int32* p = malloc(8); if (p == 0) { return 0; } p[0] = 1; p[1] = 1; uint64 a = (uint64)p; int32* q = realloc(p, 4096); int32* m = malloc(8); if (m == 0) { if (q == 0) { free(p); return 0; } free(q); return 0; } *m = 4; int32 r = 0; if ((uint64)m == a) { r = 1; } free(m); if (q == 0) { free(p); return 0; } free(q); return r; }
