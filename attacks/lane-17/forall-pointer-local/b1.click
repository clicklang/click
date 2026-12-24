verifying "b1.c";
int32 f() { ensures result == 2; } by {
    step(); step();
    let before = statement(3).entry;
    step();
    have forall (p: int32*) { at(before, p[0]) == p[0] } by { intro() { close(); } }
    step(); close();
}
