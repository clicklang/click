verifying "f.c";
int64 f(int32 p1, int32* q2) {
    requires 1 <= p1 and p1 <= 2;
    owns q2[0..3];
    requires q2[2] == 100;
    ensures result == 1;
}
