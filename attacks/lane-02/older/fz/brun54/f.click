verifying "f.c";
int64 f(int32 p1, int32 p2, int16* q3) {
    requires -4 <= p2 and p2 <= 96;
    owns q3[0..4];
    ensures result != 5;
}
