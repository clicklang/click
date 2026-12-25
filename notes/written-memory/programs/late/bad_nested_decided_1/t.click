verifying "t.c";
resource c(p: int32*) { owns uninitialized(p[0..1]); }
resource nb(p: int32*) { owns c(p); }
int32 g(int32* q) { owns nb(q); ensures result == result; }
