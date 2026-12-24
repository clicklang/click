verifying "d1.c";
int32 f() { ensures result == 2; } by {
    step(); step(); step(); step();
    have forall (p: int32*) { p != &i } by { intro() { close(); } }
    step(); step(); close();
}
