verifying "t.c";
predicate P(p: int32**) { p[0][0] == 7 }
int32 pp(int32** p) { owns p[0..1]; ensures result == 1; }
by { step(); step(); step();
  have P(p) by { reveal(P(p)); close(); }
  step_until(function.exit); close(); }
