verifying "body_fact_after_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
resource pair(n: int32*, d: int32*, s: int32*) { field k: int32; owns v: vec(n, d); fact v.tag == k; fact separate(v, memory(*s)); }
void f(int32* n, int32* d, int32* slot) { consumes p: pair(n, d, slot); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; produces *n; produces d[0..2]; } by { let { v: v } = unfold(p); unfold(v); step(); fold(v); have separate(v, memory(*slot)) by close(); unfold(v); step_until(function.exit); close(); }