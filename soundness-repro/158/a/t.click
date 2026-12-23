verifying "t.c";
contract int32* Alloc(int32* h) { allocates(result, 4); produces result[0..1]; }
int32* impl(int32* h) { if result != 0 { allocates(result, 4); produces result[0..1]; } }
int32 use(int32* (*mk)(int32*), int32* h) { requires Alloc(mk); ensures true; }
int32 top(int32* h) { ensures true; }
