resource z(s: struct S*, i: int32) { owns s->m; fact s->m[i][1] == 0; }
verifying "t.c";
int32 rd(struct S* s) { consumes z(s, 2); views s->tail; ensures result == 0; } by { unfold(z(s, 2)); step_until(function.exit); close(); }
int32 f(struct S* s) { consumes z(s, 2); owns s->tail; ensures result == 0; }
int32 run(struct S* s) { consumes s->m; owns s->tail; ensures result == 0; } by { step(); fold(z(s, 2)); step_until(function.exit); close(); }
