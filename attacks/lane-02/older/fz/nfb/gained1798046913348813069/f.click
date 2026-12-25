verifying "f.c";
int64 f(int32 p1, uint16 p2, uint16 p3, int32* q4) {
    requires p1 == 2147483647;
    requires p3 == 65534;
    owns q4[0..3];
    ensures result == 3;
}
