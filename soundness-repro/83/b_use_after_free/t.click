resource r(p: int32*, q: int32*) { owns *p; views *q; }
verifying "t.c";
int32 rd(int32* p, int32* q) { consumes r(p, q); ensures 0 == 0; } by { unfold(r(p, q)); step_until(function.exit); close(); }
int32 use(int32* p) { consumes *p; ensures 0 == 0; } by { step(); step(); branch { true => { step_until(function.exit); close(); } false => { } } step(); step(); fold(r(p, q)); step(); step_until(function.exit); close(); }
