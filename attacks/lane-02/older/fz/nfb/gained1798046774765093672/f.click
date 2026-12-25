verifying "f.c";
int64 f(int32 p1, int32 p2, int32 p3, int8* q4) {
    requires p1 == 2147483647;
    requires p2 == 7;
    requires p3 == 5;
    owns q4[0..4];
    ensures 0 == 0;
}
