authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
verifying "t.c";
void poke(int32* pool, int32* q) {
    owns slot(pool, q);
    ensures q[0] == 9;
} by { unfold(slot(pool, q)); step(); fold(slot(pool, q)); step_until(function.exit); close(); }
int32 f(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures result == 9;
} by { unfold(slot(pool, p)); step(); fold(slot(pool, p)); step(); unfold(slot(pool, p)); step(); fold(slot(pool, p)); close(); }
