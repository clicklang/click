verifying "f.c";

int32 f(int32 x, uint64 y) {
    requires 0 <= x;
    requires x <= 100;
    ensures 5 <= result;
}
