verifying "t.c";
int32 f(int32* o, int32* s) { owns uninitialized(o[0..1]); views s[0..1]; ensures result == result; }
