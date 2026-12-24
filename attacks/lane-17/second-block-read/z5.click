verifying "z.c";
predicate zero(v: int32**) { *(v[0]) == 0 }
theorem into(v: int32**) { requires *(v[0]) == 0; ensures zero(v) by { reveal(zero(v)); close(); } }
theorem out(v: int32**) { requires zero(v); ensures *(v[0]) == 0 by { reveal(zero(v)); close(); } }
int32 f() { ensures result == 7; } by {
    step(); step(); step(); step();
    have *(v[0]) == 0 by close();
    
    step();
    have *(v[0]) == 0 by close();
    step(); close();
}
