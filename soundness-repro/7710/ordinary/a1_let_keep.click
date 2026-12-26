verifying "t.c";
resource B(b: struct buf*) { owns *b; let q: int32* where b->d == q; owns q[0..1]; } extern void op(int32* p) { owns *p; }
int32 a1(struct buf* b, int32* out, int32 n) { requires aligned(b, 8); requires n >= 0; owns B(b); owns *out; ensures result == 1; } by { with (B(b)) { step(); step(); } loop { owns *out; owns B(b); decreases n; } unfold(B(b)); step(); fold(B(b)); step_until(function.exit); close(); }
