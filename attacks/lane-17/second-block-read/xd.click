verifying "x.c";
predicate zero(v: int32**) { *(v[0]) == 0 }
theorem out(v: int32**) { requires zero(v); ensures *(v[0]) == 0 by { reveal(zero(v)); close(); } }
int32 d() { owns g; requires g == 0; ensures result == 7; } by {
    step(); step();
    have zero(v) by { reveal(zero(v)); close(); }
    step();
    apply(out(v));
    step(); close();
}
