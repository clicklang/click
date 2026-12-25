verifying "f.c";
int64 f(int8 p1, int32 p2, int16 p3) {
    requires p3 == -32768;
    ensures result == 50;
}
