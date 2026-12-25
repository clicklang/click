verifying "goto_two_writes_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void f(int32* n, int32* d, int32* slot) { consumes v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); produces *n; produces d[0..2]; }
by { unfold(v); step(); fold(v); have separate(v, memory(*slot)) by close(); unfold(v); step(); fold(v); have separate(v, memory(*slot)) by close(); unfold(v); step_until(function.exit); close(); }