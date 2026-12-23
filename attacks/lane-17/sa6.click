verifying "sa6.c";
void d(int32* p) { consumes allocation(p, 4); consumes p[0..1]; }
void keep(int32* p) { owns allocation(p, 4); owns p[0..1]; }
void w(int32* p) { owns p[0..1]; ensures p[0] == 9; }
int32* id(int32* p) { ensures result == p; }
int32 isnull(int32* p) { ensures p == 0 implies result == 1; ensures p != 0 implies result == 0; }
int32 f() { ensures result == 0; }
