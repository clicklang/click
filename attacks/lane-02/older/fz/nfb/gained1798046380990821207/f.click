verifying "f.c";
int64 f(uint16 p1, int32 p2, int8 p3, uint64* q4) {
    requires 1 <= p1 and p1 <= 8;
    owns q4[0..3];
    ensures result == 66;
}
