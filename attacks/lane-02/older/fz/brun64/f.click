verifying "f.c";
int64 f(int32 p1, int32 p2, uint16 p3, uint8* q4) {
    requires p3 == 65534;
    owns q4[0..2];
    ensures result != -9;
}
