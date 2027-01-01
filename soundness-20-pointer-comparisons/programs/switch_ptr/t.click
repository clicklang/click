verifying "t.c";
int32 f(int32* a, int32* b, int32* c) { views *a; views *b; views *c; ensures result == 0 or result == 1; }
