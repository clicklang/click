verifying "t.c";
theorem same(a: int32*, b: int32*) { requires a == b; requires a[0] == 1; ensures b[0] == 1 by { close(); } }
int32 f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures result == 0; } by {
  apply(same(p, p));
  step();
  step(); close();
}
