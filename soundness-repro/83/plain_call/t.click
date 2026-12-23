resource cursor2(p: int32*) { views *p; }
verifying "t.c";
int32 both(int32* p, int32* q) { requires *p == 0; views cursor2(p); owns *q; ensures result == 0; } by { unfold(cursor2(p)); step_until(function.exit); close(); }
int32 use(int32* p) { requires *p == 0; owns *p; ensures result == 0; } by { fold(cursor2(p)); step_until(function.exit); close(); }
