verifying "t.c";
resource bi(o: int32*) { owns o[0..2]; }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures 0 == 0; } by { step_until(function.exit); have (0u64..8u64).all(|k| { defined((o as (uint8*))[k]) }) by { close(); } fold(bi(o)); close(); }
