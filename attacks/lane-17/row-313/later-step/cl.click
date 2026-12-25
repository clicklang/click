verifying "cl.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void g(int32* q) { owns *q; }
void f(int32* n, int32* d, int32* slot, int32* q) { consumes v: vec(n, d); consumes d[1..2]; owns *q; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); produces *n; produces d[0..2]; }
by { unfold(v); step(); fold(v); step(); have separate(v, memory(*slot)) by close(); unfold(v); step(); close(); }
