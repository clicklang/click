verifying "t.c";
resource bi(o: int32*) { owns o[0..2]; }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures 0 == 0; } by { have s[0] == s[0] by { close(); } have s[1] == s[1] by { close(); } step_until(function.exit); fold(bi(o)); close(); }
