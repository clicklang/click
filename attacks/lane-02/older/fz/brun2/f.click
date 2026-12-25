verifying "f.c";
int64 f(uint64 p1, int32 p2, int32 p3, uint16* q4) {
    requires p2 == 7;
    requires -4 <= p3 and p3 <= 16;
    owns q4[0..3];
    requires q4[0] == 0;
    requires q4[2] == 5;
    ensures result == 1;
}
