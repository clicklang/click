verifying "02_n5.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
resource box(n: struct h*, d: int32*) { owns vec(n, d); }

void f(struct h* n, int32* d, int32* slot) {
 owns box(n, d); consumes d[1..2]; 
 requires n->len == 1; requires slot == &d[1]; requires separate(box(n, d), memory(*slot)); }
by { with (box(n, d)) { with (vec(n, d)) { have separate(box(n, d), vec(n, d)) by close(); step(); } } step(); close(); }
