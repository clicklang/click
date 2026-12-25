verifying "loop_inv_old_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
int32 f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); }
by { step_until(statement(1).entry);
 loop { invariant 0 <= i; invariant i <= 1; invariant separate(at(function.entry, v), memory(*slot)); decreases 1 - i; owns v: vec(n, d); owns d[*n..2]; invariant 1 <= *n; invariant *n <= 2; maintain by { if *n == 1 { unfold(v); step(); fold(v); step(); close(); } else { have *n == 2 by close(); unfold(v); step(); fold(v); step(); close(); } } }
 have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }