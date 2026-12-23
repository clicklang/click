verifying "a.c";
int32 g(int32* p) { views *p; ensures result == *p; }
int32 f() { ensures result == 4; }
