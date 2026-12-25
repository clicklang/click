verifying "f.c";
int64 f(int32 p1, int64 p2, int8* q3) {
    owns q3[0..4];
    requires q3[0] == 5;
    requires q3[3] == 5;
    ensures result == 0;
}
