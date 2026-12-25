verifying "f.c";
authorized resource tok(o: int32*) {}
resource ctl(o: int32*) { owns *o; owns authority(tok(o)); fact *o == count(tok(o)); }
void h1(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;   ensures *o == old(*o) + 0; ensures count(tok(o)) == old(count(tok(o))) + 0; } by { unfold(ctl(o)); step();  fold(ctl(o)); step_until(function.exit); close(); }
void h2(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  owns tok(o); ensures *o == old(*o) + 0; ensures count(tok(o)) == old(count(tok(o))) + 0; } by { unfold(ctl(o)); create(tok(o)); destroy(tok(o)); step(); fold(ctl(o)); step_until(function.exit); close(); }
void h3(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  owns tok(o); ensures *o == old(*o) + 0; ensures count(tok(o)) == old(count(tok(o))) + 0; } by { unfold(ctl(o));  step(); fold(ctl(o)); step_until(function.exit); close(); }
void h4(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;   ensures *o == old(*o) + 0;  } by { unfold(ctl(o)); step();  fold(ctl(o)); step_until(function.exit); close(); }
void h5(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  consumes tok(o); ensures *o == old(*o) - 1;  } by { unfold(ctl(o)); step(); destroy(tok(o)); create(tok(o)); destroy(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }
void h6(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  produces tok(o); ensures *o == old(*o) + 1; ensures count(tok(o)) == old(count(tok(o))) + 1; } by { unfold(ctl(o)); create(tok(o)); step(); fold(ctl(o)); step_until(function.exit); close(); }
void h7(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  owns tok(o); owns tok(o); produces tok(o); produces tok(o); ensures *o == old(*o) + 2;  } by { unfold(ctl(o)); step(); create(tok(o)); create(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }
void h8(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  owns tok(o); ensures *o == old(*o) + 0;  } by { unfold(ctl(o)); step(); destroy(tok(o)); create(tok(o)); fold(ctl(o)); step_until(function.exit); close(); }
void h10(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  produces tok(o); ensures *o == old(*o) + 1; ensures count(tok(o)) == old(count(tok(o))) + 1; } by { unfold(ctl(o)); create(tok(o)); destroy(tok(o)); create(tok(o)); step(); fold(ctl(o)); step_until(function.exit); close(); }
void h11(int32* o) { owns ctl(o); requires 20 < *o and *o < 1000;  owns tok(o); consumes tok(o); ensures *o == old(*o) - 1;  } by { unfold(ctl(o)); destroy(tok(o)); step(); fold(ctl(o)); step_until(function.exit); close(); }
int f(int32* o, int32 b) { owns ctl(o); requires *o == 300; owns tok(o); owns tok(o); owns tok(o); produces tok(o); produces tok(o); ensures 0 == 0; }
