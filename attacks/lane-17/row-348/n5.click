verifying "n5.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource box(n: int32*, d: int32*) { owns vec(n, d); }

void f(int32* n, int32* d, int32* slot) {
 owns box(n, d); consumes d[1..2]; 
 requires *n == 1; requires slot == &d[1]; requires separate(box(n, d), memory(*slot)); }
by { with (box(n, d)) { with (vec(n, d)) { have separate(box(n, d), vec(n, d)) by close(); step(); } } step(); close(); }
