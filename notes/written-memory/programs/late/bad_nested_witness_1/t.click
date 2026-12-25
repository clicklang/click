verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
resource w(s: int32**) { owns *s; owns box(s[0]); }
int32 g(int32** s) { owns w(s); ensures result == result; }
