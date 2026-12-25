verifying "m_viewcont_F.c";
resource part(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field t: int32; views part(n, d); }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); owns *n; requires *n == 1; requires separate(v, memory(*slot)); } by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }