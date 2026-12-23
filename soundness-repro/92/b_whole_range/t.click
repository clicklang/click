verifying "t.c";
int32 get(int32* p) { views p[0..2]; ensures result == p[1]; }
int32 mid(int32* p) { owns uninitialized(p[0..2]); ensures result == result; }
