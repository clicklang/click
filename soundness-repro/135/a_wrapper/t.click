authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
resource wrap(pool: int32*, p: int32*) { owns slot(pool, p); }
verifying "t.c";
void poke(int32* pool, int32* q) {
    owns wrap(pool, q);
} by { unfold(wrap(pool, q)); unfold(slot(pool, q)); step(); fold(slot(pool, q)); fold(wrap(pool, q)); step_until(function.exit); close(); }
int32 f(int32* pool, int32* p) {
    owns slot(pool, p);
    ensures result == 7;
} by {
    unfold(slot(pool, p));
    step();
    fold(wrap(pool, p));
    step();
    unfold(wrap(pool, p));
    have p[0] == 7;
    step();
    fold(slot(pool, p));
    close();
}
int32 life() { ensures result == 7; } by {
    step(); step(); step(); step(); step();
    create(authority(slot(&pool, _)));
    create(slot(&pool, &x));
    step();
    destroy(slot(&pool, &x));
    destroy(authority(slot(&pool, _)));
    step_until(function.exit);
    close();
}
