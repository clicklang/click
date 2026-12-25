verifying "wrap_child_F.c";
resource part(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { owns c: part(n, d); }
void f(int32* n, int32* d, int32* slot) { owns vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; } by { let { c: c } = unfold(vec(n, d)); have separate(c, memory(*slot)) by close(); with(c) { step(); } have separate(c, memory(*slot)) by close(); fold(vec(n, d), { c: c }); step_until(function.exit); close(); }