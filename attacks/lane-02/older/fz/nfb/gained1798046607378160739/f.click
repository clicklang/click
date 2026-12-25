verifying "f.c";
int64 f(int64 p1, int8 p2, int32* q3) {
    requires 0 <= p1 and p1 <= 1;
    requires -4 <= p2 and p2 <= 16;
    owns q3[0..3];
    requires q3[1] == 1;
    ensures 0 == 0;
}
