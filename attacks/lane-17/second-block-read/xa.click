verifying "x.c";
predicate zero(v: struct s*) { *(v->p) == 0 }
theorem out(v: struct s*) { requires zero(v); ensures *(v->p) == 0 by { reveal(zero(v)); close(); } }
int32 a() { ensures result == 7; } by {
    step(); step(); step(); step(); step(); step();
    have zero(q) by { reveal(zero(q)); close(); }
    step();
    apply(out(q));
    step(); close();
}
