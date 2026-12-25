verifying "f.c";
int64 f(uint32 p1, int64 p2, uint8 p3) {
    requires p1 == 3;
    requires 0 <= p3 and p3 <= 100;
    ensures result == 2;
}
