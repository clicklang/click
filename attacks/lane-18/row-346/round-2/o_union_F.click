verifying "o_union_F.c";
resource vec(n: union u*, d: int32*) { owns n->len; owns d[0..n->len]; }
void f(union u* n, int32* d, int32* slot) { owns vec(n, d); consumes d[1..2]; requires n->len == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot));  } by { with (vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); step_until(function.exit); close(); }