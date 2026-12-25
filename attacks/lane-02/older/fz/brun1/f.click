verifying "f.c";
int64 f(int64 p1, int32* q2) {
    requires 0 <= p1 and p1 <= 20;
    owns q2[0..3];
    ensures result != 111113895;
}
