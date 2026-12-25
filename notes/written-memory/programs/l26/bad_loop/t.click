verifying "t.c";
resource box(p: int32*) { owns *p; }
int32 f(int32* p, int32 n) { owns uninitialized(*p); ensures result == result; } by { step(); step(); fold(box(p)); loop l { owns box(p); initialize by close(); maintain by { unfold(box(p)); step(); fold(box(p)); close(); } } step(); unfold(box(p)); close(); }
