verifying "t4_array_repair.c";
resource vec(p: int32*, d: int32*) { field tag: int32; owns p[0..4]; owns d[0..p[2]]; }
void bump(int32* p) { owns p[2..3]; } by { step_until(function.exit); close(); }
void f(int32* p, int32* d) { owns v: vec(p, d); owns d[9..10]; requires separate(v, memory(d[5..6])); } by { have separate(v, memory(d[5..6])) by close(); step(); have separate(at(function.entry, v), memory(d[5..6])) by close(); step_until(function.exit); close(); }
