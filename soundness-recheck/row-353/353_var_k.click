verifying "353_var_k.c";
int32 f(struct s** o, int32 k) { requires 0 <= k and k < 3; views o[0..3]; owns o[k][0..1]; ensures 0 == 0; }
