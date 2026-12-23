verifying "p.c";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
void h(int32* o) { owns ctl(o); requires *o < 100; ensures *o == old(*o) + 1; } by { unfold(ctl(o)); step(); create(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }
int32 g(int32* o) { owns ctl(o); requires *o == 5; ensures 1 == 2; }
