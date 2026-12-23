resource buf(p: int32*, k: int32) { owns p[0..k]; }
verifying "t.c";
void inside(int32 *p, int32 k, int32 n) {
    requires 0 <= k; requires k < n; owns p[0..n];
} by { fold(buf(p, k)); step(); unfold(buf(p, k)); step_until(function.exit); close(); }
