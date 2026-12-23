verifying "bii2.c";
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
void via(int32** o, int32 v) { views *o; owns **o; ensures **o == v; }
int32* id(int32* q) { ensures result == q; }
void set(int32* q, int32 v) { owns *q; ensures *q == v; }
void v3(int32*** o, int32 v) { views *o; views **o; owns ***o; ensures ***o == v; }
void tc(int32* p) { owns cells(p, 1); } by { unfold(cells(p, 1)); step(); fold(cells(p, 1)); step_until(function.exit); close(); }
int32 f(int32* h) { owns cells(h, 1);  ensures result == 5; } by { step_until(function.exit); close(); }
