verifying "f.c";
int64 f(uint8 p1, uint8 p2, uint16 p3) {
    requires 1 <= p3 and p3 <= 4;
    ensures 0 == 0;
}
