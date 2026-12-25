verifying "t.c";
resource two(k: int32, p: int32*) { if k > 0 { owns uninitialized(*p); } }
resource alt(k: int32, p: int32*) { if k <= 0 { owns *p; } }
int32 g(int32 k, int32* q) { owns two(k, q); owns alt(k, q); ensures result == result; } by { if k > 0 { unfold(two(k, q)); step_until(function.exit); fold(two(k, q)); close(); } else { step_until(function.exit); close(); } }
