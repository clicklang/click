verifying "param_p_n_z_n_true.c";
int32 f(uint8* p, uint8* z, uint8* u, int32 n) { requires 0 <= n and n < 4; owns uninitialized(p[0..4]); requires p + n == z + n; ensures 0 == 0; }
