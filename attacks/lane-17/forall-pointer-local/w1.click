verifying "n.c";
int32 f() { ensures result == 7; } by {
    step(); step();
    let before = statement(2).entry;
    step();
    have forall (p: int32*) { at(before, p[0]) == p[0] } by { intro() { close(); } }
    instantiate(forall (p: int32*) { at(before, p[0]) == p[0] }, &i);
    have at(before, i) == i by close();
    step(); close();
}
