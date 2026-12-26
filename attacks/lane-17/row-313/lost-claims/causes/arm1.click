import click::separation;
verifying "arm1.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void nop() { ensures 0 == 0; }
void f(struct s* p, int32* x, int32 c0) {
    owns buf(p); requires aligned(p, 8); requires p->n == 1;
    requires separate(buf(p), memory(*x));
    ensures separate(buf(p), memory(*x));
} by {
    branch ensuring { fact separate(buf(p), memory(*x)); } {
        true => { with (buf(p)) { step(); } have separate(buf(p), memory(*x)) by { close(); } }
        false => { have separate(buf(p), memory(*x)) by { close(); } }
    }
    step_until(function.exit); close();
}
