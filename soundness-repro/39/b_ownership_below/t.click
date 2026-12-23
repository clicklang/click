resource buf(p: int32*, k: int32) { owns p[0..k]; }
verifying "t.c";
void overrun(int32 *p, int32 k, int32 n) {
    requires k <= -1; requires k <= n; requires 0 < n; owns p[0..n];
} by { fold(buf(p, k)); step(); unfold(buf(p, k)); step_until(function.exit); close(); }
int32 witness(int32 *q) { owns q[0..2]; ensures result == 5; }
