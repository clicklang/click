verifying "a.c";
resource r(p: int32*, q: int32*) { owns p[0..1]; fact viewable(q[0..1]); }
void f(int32* p, int32* q) {
    owns p[0..1];
    consumes allocation(q, 4);
    consumes q[0..1];
    ensures viewable(q[0..1]);
} by {
    fold(r(p, q)); step(); unfold(r(p, q)); step_until(function.exit); close();
}
