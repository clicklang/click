verifying "t.c";
resource bi(o: int32*) { owns (o as (uint8*))[0..8]; }
void f(int32* o, int32* s) { consumes uninitialized((o as (uint8*))[0..8]); requires aligned(o, 4); views s[0..2]; produces bi(o); ensures 0 == 0; } by {  step_until(function.exit); fold(bi(o)); close(); }
