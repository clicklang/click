verifying "t.c";
int32 f(int32* o, uint8* s) { owns uninitialized((o as (uint8*))[0..4]); requires aligned(o, 4); views s[0..4]; ensures result == result; }
