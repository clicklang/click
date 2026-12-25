verifying "t.c";
resource bx(s: int32**) { owns *s; let q: int32* where s[0] == q; owns *q; }
resource bu(s: int32**) { owns *s; let q: int32* where s[0] == q; owns uninitialized(*q); }
resource bw(w: uint64*) { owns *w; let q: int32* where w[0] == address(q); owns *q; }
resource hs(k: int32) { let q: int32* where 0 == 0; owns *q; }
resource one(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource cell(p: int32*) { owns *p; }
void trash(int32* p) { consumes *p; produces uninitialized(*p); }
void keep(int32* p) { owns *p; }
void f(int32** s) { owns bx(s); } by { unfold(bx(s)); step_until(function.exit); fold(bx(s)); close(); }
