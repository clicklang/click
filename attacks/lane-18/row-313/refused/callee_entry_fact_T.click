verifying "callee_entry_fact_T.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void g(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires separate(v, memory(*slot)); ensures separate(at(function.entry, v), memory(*slot)); } by { unfold(v); step(); fold(v); step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); } by { step();  step_until(function.exit); close(); }