verifying "a.c";
int32 f(int32 p) { requires 0 <= p and p <= 4; ensures p == 4 implies result != 14; }
