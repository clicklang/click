verifying "count.c";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
contract void Step(int32* o) { owns ctl(o); requires *o < 100; }
void h(int32* o) { owns ctl(o); requires *o < 100; produces tok(o); } by { unfold(ctl(o)); step(); create(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }
int32 g(void (*k)(int32*), int32* o) { requires Step(k); owns ctl(o); requires *o == 5; ensures result == 5; }
int32 m(int32* o) { owns ctl(o); requires *o == 5; ensures result == 5; }
