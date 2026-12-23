verifying "t.c";
void take(int32 *p, int32 k) { consumes p[0..k]; }
void f(int32 *p, int32 k) { requires k == -1; consumes p[0..1]; }
