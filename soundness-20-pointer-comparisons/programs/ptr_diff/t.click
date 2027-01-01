verifying "t.c";
int32 f(int32* b, int32 i) { views b[0..10]; requires 0 <= i and i < 10; ensures result == i; }
