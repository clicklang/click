verifying "t.c";
int32* same(int32* p) { ensures result == p; }
void fill(int32* p) { owns p[0..2]; }
int32 f(int32* m) { owns m[0..1]; ensures result == 1; } by {
  step_until(loop(0).entry);
  loop { invariant i >= 0 and i <= 2; decreases 2 - i; }
}
