resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
verifying "t.c";
void f(int *n, int *d, int *slot) {
  owns *n; owns d[0..2];
  requires *n == 1;
  requires separate(vec(n, d), memory(*slot));
  ensures separate(vec(n, d), memory(*slot));
} by { step(); step_until(function.exit); close(); }
