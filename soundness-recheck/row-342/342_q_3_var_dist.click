verifying "342_q_3_var_dist.c";
extern uint8* back(uint8* u, int32 n) { ensures result + n == u; }
int32 f(int32 n) { requires 0 <= n and n < 4; ensures 0 == 0; }
