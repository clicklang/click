verifying "t.c";
contract int32* Same(int32* h) { owns h[0..1]; ensures result == h; ensures h[0] == 1; }
int32* impl(int32* h) { owns h[0..1]; ensures result == h; ensures h[0] == 1; }
int32 use(int32* (*mk)(int32*), int32* h) { requires Same(mk); owns h[0..1]; ensures result == 1; }
int32 top(int32* h) { owns h[0..1]; ensures result == 1; }
