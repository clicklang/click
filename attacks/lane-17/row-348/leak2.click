verifying "leak2.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource box(n: int32*, d: int32*) { owns vec(n, d); }

void f(int32* n, int32* d, int32* slot) {
 owns vec(n, d); consumes d[1..2]; 
 requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { with (vec(n, d)) { step(); } with (vec(n, d)) { have separate(vec(n, d), memory(*slot)) by close(); } have separate(vec(n, d), memory(*slot)) by close(); step(); close(); }
