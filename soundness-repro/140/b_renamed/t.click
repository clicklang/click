theorem t(a: int32*, b: int32*) { requires b[0] == 2; ensures let c = b; c[0] == 2 by { close(); } }
verifying "t.c";
void f(int32* p) { owns p[0..1]; requires p[0] == 1; ensures 0 == 1; } by {
  step(); step();
  apply(t(old(p), p));
  have old(p)[0] == 2 by { close(); }
  close();
}
