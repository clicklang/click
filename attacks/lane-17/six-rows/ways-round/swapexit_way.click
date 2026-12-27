verifying "swapexit.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void swp(struct s* p, struct s* q) { owns *p; owns *q; ensures p->d == old(q->d); ensures q->d == old(p->d); ensures p->n == old(p->n); ensures q->n == old(q->n); }
void f(struct s* p, struct s* q, int32* a, int32* b) {
    owns buf(p); owns buf(q); consumes b[2..3]; requires aligned(p, 8); requires aligned(q, 8);
    requires p->d == a; requires p->n == 2; requires q->n == 2;
    ensures separate(buf(q), memory(b[2]));
} by {
    with (buf(p)) { with (buf(q)) { step(); } }
    have separate(buf(q), memory(b[2])) by { close(); }
    step_until(function.exit); close();
}
