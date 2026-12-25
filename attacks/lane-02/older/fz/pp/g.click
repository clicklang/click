verifying "g.c";
int64 f(int64 p) { requires p == 5; ensures to_integer(result) == 6; }
