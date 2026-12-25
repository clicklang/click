verifying "f.c";
int64 f(uint64 p1, int8 p2, int32 p3) {
    requires p1 == 3;
    ensures 0 == 0;
}
