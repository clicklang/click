verifying "308_v16_pp_qq_m_3_k3.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, int32 m) { requires pp == qq; requires pp[0] == p; requires z == qq[0]; requires m == 3; views pp[0..1]; owns uninitialized(p[0..3]); owns uninitialized(p[m..4]); ensures 0 == 0; }
