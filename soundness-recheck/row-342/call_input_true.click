verifying "call_input_true.c";
uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
int32 g(uint8* p) { views p[0..1]; ensures 0 == 0; }
int32 f(int32 n) { requires 0 <= n and n < 4; ensures 0 == 0; }
