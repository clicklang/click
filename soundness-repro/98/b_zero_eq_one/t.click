verifying "t.c";
void g(uint8* q) { owns q[-2147483648..10]; ensures q[1] == 7; }
int32 f(uint8* p) { owns (p - 1)[-2147483648..10]; ensures 0 == 1; } by { step_until(function.exit); close(); }
