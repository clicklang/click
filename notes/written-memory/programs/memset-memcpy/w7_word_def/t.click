verifying "t.c";
resource bi(o: int32*) { owns uninitialized(o[0..2]); }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures o[0] == o[0]; } by {  step_until(function.exit); fold(bi(o)); close(); }
