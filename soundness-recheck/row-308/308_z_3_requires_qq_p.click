verifying "308_z_3_requires_qq_p.c";
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z, int32 m) { requires qq == pp; requires pp[0] == p; requires z == qq[0]; views pp[0..1]; requires m == 3; owns uninitialized(p[0..3]); owns uninitialized(p[m..4]); ensures 0 == 0; }
