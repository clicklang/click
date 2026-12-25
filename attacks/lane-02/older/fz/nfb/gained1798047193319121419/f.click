verifying "f.c";
int64 f(int32 p1, uint16 p2) {
    requires 1 <= p1 and p1 <= 101;
    requires 1 <= p2 and p2 <= 21;
    ensures 0 == 0;
}
