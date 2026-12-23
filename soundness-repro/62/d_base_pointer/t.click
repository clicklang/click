resource tgt(pp: int32**) { owns (*pp)[0..1]; }
verifying "t.c";
void grow(int32 **pp, int32 *r) { owns *pp; consumes (*pp)[0..1]; } by { fold(tgt(pp)); step(); unfold(tgt(pp)); step_until(function.exit); close(); }
int32 witness(int32 **pp, int32 *r) { owns *pp; consumes (*pp)[0..1]; owns r[0..1]; ensures result == 5; }
