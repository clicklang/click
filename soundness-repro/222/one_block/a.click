verifying "a.c";
int32 rd(int32* b, int32 n) { owns uninitialized(b[0..n]); ensures result <= 1073741823; }
int32 f() { ensures result == 0; }
