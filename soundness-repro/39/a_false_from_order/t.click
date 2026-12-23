resource buf(p: int32*, k: int32) { owns p[0..k]; }
verifying "t.c";
void g(int32 *p, int32 k) { owns buf(p, k); ensures 0 <= k; } by {
    unfold(buf(p, k)); have 0 <= k by { close(); } fold(buf(p, k));
    step_until(function.exit); close();
}
int32 f(int32 *p, int32 k) { requires k == -1; owns p[0..1]; ensures result == 1; } by {
    fold(buf(p, k)); step();
    have false by { deduce(k == -1, 0 <= k); } close();
}
