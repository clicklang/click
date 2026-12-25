verifying "308_p_3.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, int32 m) {  requires m == 3; owns uninitialized(p[0..3]); owns uninitialized(p[m..4]); ensures 0 == 0; }
