resource z(p: int32*, q: int32*) { owns p[0..1]; fact forall (p: int32*) { p == q implies p[0] == 0 }; }
verifying "t.c";
int32 rd(int32* p, int32* q) { consumes z(p, q); views q[0..1]; ensures result == 0; } by {
    unfold(z(p, q));
    have q[0] == 0 by { instantiate(forall (r: int32*) { r == q implies r[0] == 0 }, q); close(); }
    step_until(function.exit); close();
}
int32 f(int32* p, int32* q) { consumes z(p, q); owns q[0..1]; ensures result == 0; }
