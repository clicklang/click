resource z(p: int32*) { owns p[0..1]; fact forall (k: int32) { 0 <= k and k < 1 implies (forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }) }; }
verifying "t.c";
int32 g(int32 *p) { owns z(p); views p[1..9]; ensures result == 0; } by {
    unfold(z(p));
    have forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 } by { instantiate(forall (k: int32) { 0 <= k and k < 1 implies (forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }) }, 0); close(); }
    have p[5] == 0 by { instantiate(forall (k: int32) { 0 <= k and k < 9 implies p[k] == 0 }, 5); close(); }
    fold(z(p)); step_until(function.exit); close();
}
int32 f(int32 *p) { owns z(p); owns p[1..9]; ensures result == 0; }
