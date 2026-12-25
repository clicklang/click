verifying "p.c";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
resource pair(o: int32*) { owns tok(o); owns tok(o); }
resource opt(o: int32*, b: int32) { if b != 0 { owns tok(o); } }
void h(int32* o) { owns *o; owns authority(tok(o)); requires *o == count(tok(o)); requires 20 < *o and *o < 1000; consumes tok(o); ensures count(tok(o)) == old(count(tok(o))) - 1; } by { step_until(function.exit); close(); }
int f(int32* o) { owns *o; owns authority(tok(o)); requires *o == count(tok(o)); requires *o == 300; consumes tok(o); ensures 0 == 1; }
