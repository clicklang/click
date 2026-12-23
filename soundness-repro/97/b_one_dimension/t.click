resource z(s: struct S*, i: int32) { owns s->m; fact s->m[i] == 0; }
verifying "t.c";
int32 rd(struct S* s) { owns z(s, 9); views s->tail; ensures 0 == 0; }
