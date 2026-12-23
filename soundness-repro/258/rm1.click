resource c(d: int32*, o: uint8*) { owns o[0..2]; forall (k: int32) where 1 <= k and k < 2 { if (o[k] as int32) == 1 { owns d[k..k + 1]; } } }
verifying "rm1.c";
void f(int32* d, int32* w) { owns (w as (uint8*))[0..2]; owns w[1..2]; ensures 1 == 1; } by {
 step();
 have forall (k: int32) { 1 <= k and k < 2 implies w[k] == 0 } by { intro() { intro() { have k == 1; close(); } } }
 fold(c(d, w as (uint8*))[..]);
 fold(c(d, w as (uint8*)));
 step();
 unfold(c(d, w as (uint8*)));
 unfold(c(d, w as (uint8*))[1]);
 step(); step_until(function.exit); close(); }
int32 g(int32* d, int32* w) { owns (w as (uint8*))[0..2]; owns w[1..2]; owns d[1..2]; ensures result == 5; }
