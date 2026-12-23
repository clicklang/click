resource z(p: int32*, k: int32) { owns p[0..1]; fact 0 <= k and k < 1; fact forall (j: int32) { j == 0 implies p[0] == 0 }; }
verifying "t.c";
int32 rd(int32* p) { consumes z(p, 0); ensures result == 0; } by {
    unfold(z(p, 0));
    have p[0] == 0 by { instantiate(forall (j: int32) { j == 0 implies p[0] == 0 }, 0); close(); }
    step_until(function.exit); close();
}
