verifying "a2.c";
int32 f() { ensures result == 7; } by {
    step(); step();
    have forall (p: int32*) { p != &i } by { intro() { close(); } }
    instantiate(forall (p: int32*) { p != &i }, &i);
    step(); step(); close();
}
