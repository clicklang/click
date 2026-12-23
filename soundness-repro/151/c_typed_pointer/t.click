verifying "t.c";
predicate P(q: int32*) { q[0] == 7 }
void w(int32* p) { owns p[0..1]; requires P(p); ensures P(p); ensures p[0] == 1; }
