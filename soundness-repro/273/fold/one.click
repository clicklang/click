resource pair(p: int32*, q: int32*) { views *p; owns *q; }
verifying "one.c";
int32 f(int32* p, int32* q) { consumes *p; requires p == q; requires *p == 0; ensures result == 0; } by { fold(pair(p, q)); unfold(pair(p, q)); step(); have *p == 0 by close(); step_until(function.exit); close(); }
