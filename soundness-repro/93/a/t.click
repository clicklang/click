verifying "t.c";
int32 mid(int32* p, int32* q) { requires p == q; owns uninitialized(p[0..2]); ensures result == result; }
int32 top() { ensures result == 0 or result == 1; }
