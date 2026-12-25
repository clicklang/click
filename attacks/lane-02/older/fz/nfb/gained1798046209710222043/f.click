verifying "f.c";
int64 f(int32 p1, int64 p2, int32 p3) {
    requires 0 <= p1 and p1 <= 20;
    requires p2 == 5;
    requires p3 == 1;
    ensures result == 0;
}
