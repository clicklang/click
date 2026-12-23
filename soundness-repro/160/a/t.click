verifying "t.c";
predicate P(p: int32**) { p[0][0] == 7 }
theorem t(p: int32**) { requires P(p); ensures p[0][0] == 7 by { reveal(P(p)); close(); } }
int32 pp(int32** p) { owns p[0..1]; ensures 0 == 1; }
by { step(); step(); step();
  have P(p) by { reveal(P(p)); close(); }
  step();
  have P(p) by { close(); }
  apply(t(p));
  have x == 7 by { close(); } have x == 1 by { close(); } have 0 == 1 by { close(); }
  step_until(function.exit); close(); }
