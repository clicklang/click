verifying "347_padding_two_names.c";
int32 f(struct s* p, struct s** o, struct s** oo, struct s* z) { views o[0..1]; requires oo == o; requires o[0] == p; requires z == oo[0]; views *p; ensures 0 == 0; }
