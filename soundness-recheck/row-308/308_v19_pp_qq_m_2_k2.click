verifying "308_v19_pp_qq_m_2_k2.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, int32 m) { requires pp == qq; requires pp[0] == p; requires z == qq[0]; requires m == 2; views pp[0..1]; owns uninitialized(p[0..2]); owns uninitialized(p[m..4]); ensures 0 == 0; }
