verifying "p.c";
int32 pick(int32 c, int32 i) {
    requires 0 <= i and i < 3;
    owns g[0..4];
    ensures result == old((g + i)[1]);
} by {
    step(); step(); step();
    branch { true => { step(); } false => { step(); } }
    step();
    close();
}
