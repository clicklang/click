verifying "m_parent_T.c";
resource part(n: int32*, d: int32*) { field t: int32; views *n; owns d[0..*n]; }
resource top(n: int32*, d: int32*) { field t: int32; owns c: part(n, d); fact c.t == t; }
void f(int32* n, int32* d, int32* slot) { owns v: top(n, d); owns *n; requires *n == 1; requires separate(v, memory(*slot)); } by { step();  step_until(function.exit); close(); }