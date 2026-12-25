verifying "09_callee.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
resource box(n: struct h*, d: int32*) { owns vec(n, d); }

void h(struct h* n) { owns *n; ensures n->len == 2; } by { step(); step(); close(); }
void f(struct h* n, int32* d, int32* slot) {
 owns vec(n, d); consumes d[1..2]; 
 requires n->len == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { with (vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); step(); close(); }
