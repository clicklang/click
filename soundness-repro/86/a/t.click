verifying "t.c";
int32 g(int32* old) { ensures result == 0; }
int32 argfreed() { ensures result == 0; }
