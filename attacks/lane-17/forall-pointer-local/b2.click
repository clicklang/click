verifying "b2.c";
int32 f() { ensures result == 2; } by {
    step(); step();
    let before = statement(2).entry;
    step();
    have forall (p: int32*) { viewable(p[0..1]) implies at(before, p[0]) == p[0] } by { intro() { close(); } }
    step(); close();
}
