verifying "t3_array.c";
resource vec(p: int32*, d: int32*) { field tag: int32; owns p[0..4]; owns d[0..p[2]]; }
void bump(int32* p) { owns p[2..3]; } by { step_until(function.exit); close(); }
void f(int32* p, int32* d) { owns v: vec(p, d); owns d[9..10]; requires separate(v, memory(d[5..6])); ensures separate(v, memory(d[5..6])); } by { step_until(function.exit); close(); }
