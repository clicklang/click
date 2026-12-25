verifying "f.c";
int64 f(int32 p1, uint32 p2, int32* q3) {
    owns q3[0..4];
    requires q3[0] == 100;
    requires q3[1] == 5;
    ensures 0 == 0;
}
