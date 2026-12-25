verifying "f.c";
int64 f(int16 p1, int8 p2, uint64 p3) {
    requires p2 == 0;
    ensures 0 == 0;
}
