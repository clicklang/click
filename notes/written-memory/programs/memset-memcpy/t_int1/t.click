verifying "t.c";
resource bi(o: int32*) { owns o[0..2]; }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures 0 == 0; } by { step_until(function.exit); have o[0] == s[0] by { close(); } have o[1] == s[1] by { close(); } have defined(o[0]) by { close(); } have defined(o[1]) by { close(); } fold(bi(o)); close(); }
