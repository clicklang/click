verifying "03_n6.c";
resource vec(n: struct h*, d: int32*) { owns *n; owns d[0..n->len]; }
resource box(n: struct h*, d: int32*) { owns vec(n, d); }

void f(struct h* n, int32* d, int32* slot) {
 owns box(n, d); consumes d[1..2]; 
 requires n->len == 1; requires slot == &d[1]; requires separate(box(n, d), memory(*slot)); }
by { with (box(n, d)) { have separate(box(n, d), vec(n, d)) by close(); with (vec(n, d)) { step(); } } step(); close(); }
