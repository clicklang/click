verifying "t.c";
theorem z(p: int32*, q: int32*) { requires p == q; ensures p[0] == q[0] by { close(); } }
void seti(int32* p) { requires p[0] == 0; owns p[0]; ensures 0 == 1; } by {
  step_until(function.exit);
  have p[0] == old(p[0]) by { apply(z(p, old(p))); close(); }
  have 0 == 1 by { close(); }
  close();
}
