verifying "t.c";
resource bi(o: int32*) { owns o[0..2]; }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures 0 == 0; } by { step_until(function.exit); have forall (k: int32) { 0 <= k and k < 2 implies defined(o[k]) } by { close(); } fold(bi(o)); close(); }
