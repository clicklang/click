verifying "t.c";
int32 f(uint8* o, uint8* s) { owns uninitialized(o[0..4]); requires aligned(o, 4); views s[0..4]; ensures result == result; }
