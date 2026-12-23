resource z(p: int32*, k: int32) { owns p[0..1]; fact 0 <= k and k < 1; fact forall (k: int32) { k == 5 implies p[k] == 0 }; }
verifying "t.c";
int32 rd(int32* p) { consumes z(p, 0); views p[5..6]; ensures result == 0; } by {
    unfold(z(p, 0));
    have p[5] == 0 by { instantiate(forall (k: int32) { k == 5 implies p[k] == 0 }, 5); close(); }
    step_until(function.exit); close();
}
int32 f(int32* p) { consumes z(p, 0); owns p[5..6]; ensures result == 0; }
int32 run(int32* p) { consumes p[0..1]; owns p[5..6]; ensures result == 0; } by {
    step();
    have forall (k: int32) { k == 5 implies p[k] == 0 } by { intro() { intro() { rewrite(k, 5); close(); } } }
    fold(z(p, 0)); step_until(function.exit); close();
}
