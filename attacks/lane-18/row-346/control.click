verifying "control.c";
resource vec(n: int32*, d: int32*) {  owns *n; owns d[0..*n]; }
void put(int32* n, int32* d) { owns vec(n, d); requires *n == 2; ensures *n == 2; } by { unfold(vec(n, d)); step(); fold(vec(n, d)); step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { consumes vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(vec(n, d), memory(*slot)); produces *n; produces d[0..2]; ensures *n == 2;  } by { with(vec(n, d)) { step(); }  step();  unfold(vec(n, d)); step_until(function.exit); close(); }
int32 go(int32* n, int32* a, int32* s) { owns *n; owns a[0..2]; requires s == &a[1]; ensures result == result; } by { step(); step(); fold(vec(n, a)); step(); step_until(function.exit); close(); }
int32 run() { ensures result == result; } by { step_until(function.exit); close(); }
