verifying "f.c";
int64 f(uint8 p1, int64 p2, int32 p3, int32* q4) {
    requires p3 == 3;
    owns q4[0..3];
    requires q4[0] == 2;
    ensures 0 == 0;
}
