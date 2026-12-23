resource pair(p: int32*, q: int32*) { views *p; owns *q; }
verifying "t.c";
int32 store(int32* p, int32* q) { consumes pair(p, q); requires viewable(p[0..1]); requires *p == 0; ensures result == 0; } by { unfold(pair(p, q)); step_until(function.exit); close(); }
int32 use(int32* p) { consumes *p; requires *p == 0; ensures result == 0; } by { fold(pair(p, p)); step_until(function.exit); close(); }
