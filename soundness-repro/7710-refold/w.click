import click::separation;
verifying "w.c";
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource box(p: int32*) { owns cell(p); }
theorem ne(a: int32*, b: int32*) { requires separate(memory(*a), memory(*b)); ensures a != b; }
int32 f(int32* a, int32* b) { consumes *a; consumes *b; ensures result == 7; } by {
    fold(cell(a)); fold(r(0));
    have separate(r(0), memory(*b)) by close();
    let { q: x } = unfold(r(0)); fold(box(x)); fold(cell(b)); fold(r(0));
    have separate(r(0), memory(*b)) by close();
    let { q: y } = unfold(r(0));
    apply(separation::contains_refl(memory(*b)));
    apply(separation::separate_restrict(r(0), memory(*b), cell(y), memory(*b)));
    unfold(cell(y));
    apply(separation::separate_restrict(cell(y), memory(*b), memory(*y), memory(*b)));
    apply(ne(y, b));
    step(); close();
}
