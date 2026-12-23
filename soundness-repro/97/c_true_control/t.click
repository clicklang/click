resource z(s: struct S*) { owns s->m; fact s->m[1][1] == 0; }
verifying "t.c";
int32 rd(struct S* s) { consumes z(s); ensures result == 0; } by { unfold(z(s)); step_until(function.exit); close(); }
