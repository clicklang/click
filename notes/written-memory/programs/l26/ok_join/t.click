verifying "t.c";
resource box(p: int32*) { owns *p; }
int32 h(int32* p) { owns box(p); ensures result == result; } by { unfold(box(p)); step(); fold(box(p)); close(); }
int32 f(int32* x, int32 c) { consumes uninitialized(*x); produces box(x); ensures result == result; } by { branch { true => { step(); fold(box(x)); } false => { step(); fold(box(x)); } } step_until(function.exit); close(); }
