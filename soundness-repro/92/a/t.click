verifying "t.c";
int32 get(int32* p) { views p[0..2]; ensures result == p[1]; }
int32 mid(int32* p) { owns p[0..1]; owns uninitialized(p[1..2]); ensures result == result; }
int32 top() { ensures result == 0 or result == 1; }
