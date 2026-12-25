verifying "t.c";
resource box(p: int32*) { if p != 0 { owns allocation(p, 4); owns uninitialized(p[0..1]); } }
int32* mk() { produces box(result); }
int32 g(int32* q) { consumes box(q); }
int32 top() { ensures result == result; }
