verifying "01_leak2.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
resource box(n: struct h*, d: int32*) { owns vec(n, d); }

void f(struct h* n, int32* d, int32* slot) {
 owns vec(n, d); consumes d[1..2]; 
 requires n->len == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { with (vec(n, d)) { step(); } with (vec(n, d)) { have separate(vec(n, d), memory(*slot)) by close(); } have separate(vec(n, d), memory(*slot)) by close(); step(); close(); }
