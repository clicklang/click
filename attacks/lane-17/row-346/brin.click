verifying "brin.c";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource box(n: int32*, d: int32*) { owns vec(n, d); }

void f(int32* n, int32* d, int32* slot, int32* q, int32 c) {
 owns vec(n, d); consumes d[1..2]; owns *q;
 requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); }
by { branch { true => { with (vec(n, d)) { step(); } have separate(vec(n, d), memory(*slot)) by close(); } false => { } } step(); step(); close(); }
