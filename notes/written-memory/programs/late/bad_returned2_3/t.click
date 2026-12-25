verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
extern int32* mk(int32 n) { produces box(result); }
int32 g(int32 n) { ensures result == result; } by { step(); step(); step(); step(); branch { true => { step(); close(); } false => {} } unfold(box(q)); step(); step(); close(); }
