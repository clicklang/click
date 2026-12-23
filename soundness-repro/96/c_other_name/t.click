resource z(p: int32*, q: int32*) { owns p[0..1]; fact forall (r: int32*) { r == q implies r[0] == 0 }; }
verifying "t.c";
int32 rd(int32* p, int32* q) { owns z(p, q); views q[0..1]; ensures 0 == 0; }
