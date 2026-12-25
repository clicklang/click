verifying "f.c";

int32 f(int32 x) {
    requires 0 <= x;
    requires x <= 100;
    ensures 0 <= result;
}
