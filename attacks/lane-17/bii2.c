void via(int32** o, int32 v) { **o = v; }
int32* id(int32* q) { return q; }
void set(int32* q, int32 v) { *q = v; }
void v3(int32*** o, int32 v) { ***o = v; }
void tc(int32* p) { *p = 6; }
int32 f(int32* h) { int32 y = 2; int32 z = 2; int32* p = &y; tc(h); via(&p, 5); if (y == 2) { return 2; } return 5; }
