verifying "t.c";
resource box(p: int32*) { owns *p; }
void mess(int32* p) { consumes *p; produces uninitialized(*p); } by { step_until(function.exit); close(); }
int32 f(int32* p, int32 n) { consumes *p; produces uninitialized(*p); ensures result == 0; } by { step(); step(); step(); step(); fold(box(p)); loop { owns box(p); invariant 0 <= i and i <= 2; decreases 2 - i; maintain by { unfold(box(p)); step(); step(); step(); fold(box(p)); close(); } } unfold(box(p)); step(); close(); }
