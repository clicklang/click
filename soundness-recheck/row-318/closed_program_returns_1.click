verifying "closed_program_returns_1.c";
import click::separation;

resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
int32 f(int32* a, int32* b) { consumes *b; consumes r(0); ensures result == 7; } by {
    let { q: x } = unfold(r(0)); have contains(r(0), cell(x)) by close();
    fold(box(x)); fold(cell(b)); fold(r(0)); unfold(box(x));
    have separate(r(0), cell(x)) by close();
    apply(separation::contains_refl(cell(x)));
    apply(separation::separate_restrict(r(0), cell(x), cell(x), cell(x)));
    unfold(cell(x));
    apply(separation::separate_restrict(cell(x), cell(x), memory(*x), memory(*x)));
    apply(ne(x, x));
    step(); close();
}
void mk(int32* p) { consumes *p; produces r(0); } by { fold(cell(p)); fold(r(0)); step_until(function.exit); close(); }
int32 run() { consumes gx; consumes gy; ensures result == 7; }
