verifying "t.c";
int32 f(int32* o) { owns uninitialized(o[0..1]); ensures result == result; }
