verifying "a.c";
int32 f(int32* c) { owns uninitialized(c[-2..0]); ensures result == 1; }
int32 g() { ensures result == 1; }
