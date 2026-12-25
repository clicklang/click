verifying "f.c";
int64 f(int32 p1, uint8* q2) {
    owns q2[0..3];
    requires q2[1] == 0;
    requires q2[2] == 100;
    ensures result == 6;
}
