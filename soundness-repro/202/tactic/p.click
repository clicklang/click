verifying "p.c";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
tactic bump(o: int32*) { owns *o; owns authority(tok(o)); requires *o == count(tok(o)) + 1; requires *o < 100; ensures *o == count(tok(o)); ensures *o == old(*o); } by { create(tok(o)); }
int32 g(int32* o) { owns ctl(o); requires *o == 5; ensures result == 5; } by { unfold(ctl(o)); step(); bump(o); step(); fold(ctl(o)); close(); }
