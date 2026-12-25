verifying "t.c";
resource bx(s: int32**) { owns *s; let q: int32* where s[0] == q; owns *q; }
resource bu(s: int32**) { owns *s; let q: int32* where s[0] == q; owns uninitialized(*q); }
resource bw(w: uint64*) { owns *w; let q: int32* where w[0] == address(q); owns *q; }
resource hs(k: int32) { let q: int32* where 0 == 0; owns *q; }
resource one(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource cell(p: int32*) { owns *p; }
int32 f(int32** s, int32** t) { owns bu(s); owns bx(t); ensures result == result; } by { unfold(bx(t)); unfold(bu(s)); step_until(function.exit); fold(bx(t)); fold(bu(s)); close(); }
