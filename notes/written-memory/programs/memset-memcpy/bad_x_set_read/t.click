verifying "t.c";
int32 f(uint8* o) { owns uninitialized(o[0..8]); ensures result == result; }
