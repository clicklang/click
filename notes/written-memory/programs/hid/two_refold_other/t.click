verifying "t.c";
resource bx(s: int32**) { owns *s; let q: int32* where s[0] == q; owns *q; }
void trash(int32* p) { consumes *p; produces uninitialized(*p); }
void f(int32** s, int32** t) { consumes bx(s); owns bx(t); } by { unfold(bx(s)); unfold(bx(t)); step_until(function.exit); fold(bx(t)); close(); }
