verifying "t.c";
void f(int32* a, int32* b) { owns *a; owns *b; ensures 0 == 0; }
