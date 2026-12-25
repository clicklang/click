verifying "05_lr2.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
void f(struct h* n, int32* d, int32* slot) {
 owns vec(n, d); owns d[1..2];
 requires n->len == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { step(); step();
  loop { decreases 1 - i; invariant 0 <= i; invariant i <= 1; owns vec(n, d); invariant n->len == 1; owns d[1..2];
  initialize by close();
  maintain by { with (vec(n, d)) { step(); have separate(vec(n, d), memory(*slot)) by close(); step(); } step(); close(); } }
  step_until(function.exit); close(); }
