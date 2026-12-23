resource v(q: int32*) { owns *q; fact *q == 0; }
resource r(p: int32*, q: int32*) { owns *p; views v(q); }
verifying "t.c";
int32 rd(int32* p, int32* q) { consumes r(p, q); ensures result == 0; } by { unfold(r(p, q)); observe(v(q)); step_until(function.exit); close(); }
int32 use(int32* p, int32* q) { consumes *p; owns *q; ensures result == 0; } by { step(); step(); fold(v(q)); fold(r(p, q)); unfold(v(q)); step(); step_until(function.exit); close(); }
