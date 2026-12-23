resource z(p: int32*) { owns p[0..1]; fact forall (k: int32) { 0 <= k and k < 1 implies p[k] == 0 }; }
verifying "t.c";
int32 g(int32 *p) { owns z(p); ensures result == 0; } by {
    unfold(z(p));
    have p[0] == 0 by { instantiate(forall (k: int32) { 0 <= k and k < 1 implies p[k] == 0 }, 0); close(); }
    step_until(function.exit); fold(z(p)); close();
}
