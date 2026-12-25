verifying "param_p_z_n_n_true.c";
int32 f(uint8* p, uint8* z, uint8* u, int32 n) { requires 0 <= n and n < 4; owns uninitialized(p[0..4]); requires p + n == u; requires z + n == u; ensures 0 == 0; }
