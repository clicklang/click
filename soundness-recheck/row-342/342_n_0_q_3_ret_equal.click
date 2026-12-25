verifying "342_n_0_q_3_ret_equal.c";
extern uint8* back(uint8* u, int32 n) { ensures result + n == u; }
int32 f(int32 n) { requires n == 2; ensures 0 == 0; }
