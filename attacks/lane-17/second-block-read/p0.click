verifying "z.c";
function first(v: int32**) -> int32 { *(v[0]) }
theorem in1(v: int32**) { requires *(v[0]) == 0; ensures first(v) == 0 by { reveal(first(v)); close(); } }
theorem out(v: int32**) { requires first(v) == 0; ensures *(v[0]) == 0 by { reveal(first(v)); close(); } }
int32 f() { ensures result == 7; } by {
    step(); step(); step(); step();
    have *(v[0]) == 0 by close();
    apply(in1(v));
    step();
    have first(v) == 0 by close();
    apply(out(v));
    step(); close();
}
