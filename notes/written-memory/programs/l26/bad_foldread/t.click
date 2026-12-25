verifying "t.c";
resource box(p: int32*) { owns *p; }
int32 f(int32* p) { owns uninitialized(*p); ensures result == result; } by { fold(box(p)); step(); unfold(box(p)); close(); }
