verifying "t.c";
theorem t(a: int32*) { requires a[0] == 1; ensures (let b = a + 0; b[0]) == 1 by { close(); } }
int32 f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures result == 1; } by {
  step();
  apply(t(old(p)));
  step(); close();
}
