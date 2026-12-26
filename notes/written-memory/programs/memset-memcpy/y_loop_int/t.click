verifying "t.c";
int32 f(int32* o, uint8* s) { owns uninitialized(o[0..1]); views s[0..4]; ensures result == result; }
