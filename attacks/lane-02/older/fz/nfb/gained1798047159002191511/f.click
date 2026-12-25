verifying "f.c";
int64 f(uint32 p1, uint32* q2) {
    owns q2[0..3];
    ensures 0 == 0;
}
