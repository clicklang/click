verifying "a.c";
int32 f(int32* p) { owns *p; ensures at(loop(0).entry, *p) == 3; }
